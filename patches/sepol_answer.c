// SPDX-License-Identifier: GPL-2.0-only
/*
 * Answer selinuxfs /context and /access queries from the pre-KSU policy copy.
 *
 * The lightweight selinux_hide backend makes hidden queries fail with -EINVAL,
 * which an oracle cannot tell apart from a tampered policy.  The main branch
 * instead keeps a copy of the original policy and answers those queries with
 * the same result a clean device would return.  This file ports that answering
 * path (my_write_context / my_write_access) onto the builtin backend and
 * installs it by replacing the selinuxfs write_op[] slots through a fixmap poke,
 * which is the only write path MTK MKP allows here.
 */

#include <linux/slab.h>
#include <linux/uaccess.h>
#include <linux/sched.h>
#include <linux/smp.h>
#include <linux/mm.h>
#include <asm/fixmap.h>
#include <asm/cacheflush.h>
#include "ss/context.h"
#include "ss/policydb.h"
#include "ss/sidtab.h"
#include "ss/services.h"
#include "ss/avtab.h"

extern struct selinux_policy *backup_sepolicy;

#ifndef SECSID_NULL
#define SECSID_NULL 0
#endif

#define KSU_ORACLE_LIMIT (PAGE_SIZE - 64)

/* selinuxfs inode numbers, mirroring selinuxfs.c */
enum {
	KSU_SEL_ROOT_INO = 2,
	KSU_SEL_LOAD,
	KSU_SEL_ENFORCE,
	KSU_SEL_CONTEXT,
	KSU_SEL_ACCESS,
};

typedef ssize_t (*ksu_write_op_fn)(struct file *, char *, size_t);

static ksu_write_op_fn *ksu_write_op;
static ksu_write_op_fn ksu_orig_context_write;
static ksu_write_op_fn ksu_orig_access_write;

static int (*ksu_string_to_context)(struct policydb *, struct sidtab *, const char *,
				    struct context *, u32);
static int (*ksu_context_to_string)(struct policydb *, struct context *, char **, u32 *);
static void (*ksu_compute_av)(struct policydb *, struct context *, struct context *, u16,
			      struct av_decision *, struct extended_perms *);

/* walk init_mm to get the physical address; fixmap cannot map via vmap here */
static unsigned long ksu_phys_from_virt(unsigned long addr)
{
	struct mm_struct *mm = &init_mm;
	pgd_t *pgd;
	p4d_t *p4d;
	pud_t *pud;
	pmd_t *pmd;
	pte_t *pte;

	pgd = pgd_offset(mm, addr);
	if (pgd_none(*pgd) || pgd_bad(*pgd))
		return 0;

	p4d = p4d_offset(pgd, addr);
	if (p4d_none(*p4d) || p4d_bad(*p4d))
		return 0;
#if defined(p4d_leaf)
	if (p4d_leaf(*p4d))
		return __p4d_to_phys(*p4d) + (addr & ~P4D_MASK);
#endif

	pud = pud_offset(p4d, addr);
	if (pud_none(*pud) || pud_bad(*pud))
		return 0;
#if defined(pud_leaf)
	if (pud_leaf(*pud))
		return __pud_to_phys(*pud) + (addr & ~PUD_MASK);
#endif

	pmd = pmd_offset(pud, addr);
#if defined(pmd_leaf)
	if (pmd_leaf(*pmd))
		return __pmd_to_phys(*pmd) + (addr & ~PMD_MASK);
#endif
	if (pmd_none(*pmd) || pmd_bad(*pmd))
		return 0;

	pte = pte_offset_kernel(pmd, addr);
	if (!pte || !pte_present(*pte))
		return 0;

	return __pte_to_phys(*pte) + (addr & ~PAGE_MASK);
}

static int ksu_poke_ro(void *dst, void *src, size_t len)
{
	unsigned long phys = ksu_phys_from_virt((unsigned long)dst);
	void *map;
	int ret;

	if (!phys)
		return -ENOENT;

	map = set_fixmap_offset(FIX_TEXT_POKE0, phys);
	ret = (int)copy_to_kernel_nofault(map, src, len);
	clear_fixmap(FIX_TEXT_POKE0);
	if (!ret) {
		dcache_clean_inval_poc((unsigned long)dst, (unsigned long)dst + len);
		kick_all_cpus_sync();
	}
	return ret;
}

static bool ksu_answer_should_handle(void)
{
	if (!backup_sepolicy || !backup_sepolicy->sidtab)
		return false;
	if (!ksu_is_seccomp_enabled())
		return false;
	return current_uid().val >= 10000;
}

static ssize_t ksu_answer_write_context(struct file *file, char *buf, size_t size)
{
	struct policydb *db;
	char *tmp, *canon = NULL;
	struct context ctx;
	ssize_t rc;
	u32 len = 0;

	if (!ksu_answer_should_handle() || !ksu_string_to_context || !ksu_context_to_string)
		return ksu_orig_context_write(file, buf, size);

	if (!size || size > KSU_ORACLE_LIMIT)
		return -EINVAL;

	tmp = kmemdup_nul(buf, size, GFP_KERNEL);
	if (!tmp)
		return -ENOMEM;

	db = &backup_sepolicy->policydb;
	context_init(&ctx);
	rc = ksu_string_to_context(db, backup_sepolicy->sidtab, tmp, &ctx, SECSID_NULL);
	kfree(tmp);
	if (rc) {
		context_destroy(&ctx);
		return rc;
	}

	rc = ksu_context_to_string(db, &ctx, &canon, &len);
	context_destroy(&ctx);
	if (rc)
		return rc;

	rc = -ERANGE;
	if (len <= KSU_ORACLE_LIMIT) {
		memcpy(buf, canon, len);
		rc = len;
	}
	kfree(canon);
	return rc;
}

static ssize_t ksu_answer_write_access(struct file *file, char *buf, size_t size)
{
	struct policydb *db;
	struct context sctx, tctx;
	struct av_decision avd;
	char *scon = NULL, *tcon = NULL;
	u16 tclass;
	ssize_t rc;

	if (!ksu_answer_should_handle() || !ksu_string_to_context || !ksu_compute_av)
		return ksu_orig_access_write(file, buf, size);

	if (!size || size > KSU_ORACLE_LIMIT)
		return -EINVAL;

	scon = kzalloc(size + 1, GFP_KERNEL);
	tcon = kzalloc(size + 1, GFP_KERNEL);
	if (!scon || !tcon) {
		rc = -ENOMEM;
		goto out;
	}

	rc = -EINVAL;
	if (sscanf(buf, "%s %s %hu", scon, tcon, &tclass) != 3)
		goto out;

	db = &backup_sepolicy->policydb;
	context_init(&sctx);
	context_init(&tctx);

	rc = ksu_string_to_context(db, backup_sepolicy->sidtab, scon, &sctx, SECSID_NULL);
	if (rc) {
		context_destroy(&sctx);
		context_destroy(&tctx);
		goto out;
	}

	rc = ksu_string_to_context(db, backup_sepolicy->sidtab, tcon, &tctx, SECSID_NULL);
	if (rc) {
		context_destroy(&sctx);
		context_destroy(&tctx);
		goto out;
	}

	rc = -EINVAL;
	if (tclass) {
		memset(&avd, 0, sizeof(avd));
		avd.auditdeny = 0xffffffff;
		ksu_compute_av(db, &sctx, &tctx, tclass, &avd, NULL);
		avd.seqno = 1;
		rc = scnprintf(buf, KSU_ORACLE_LIMIT, "%x %x %x %x %u %x",
			       avd.allowed, 0xffffffff, avd.auditallow, avd.auditdeny,
			       avd.seqno, avd.flags);
	}

	context_destroy(&sctx);
	context_destroy(&tctx);
out:
	kfree(scon);
	kfree(tcon);
	return rc;
}

void ksu_sepol_answer_init(void)
{
	ksu_write_op_fn fn;

	if (!backup_sepolicy) {
		pr_warn("sepol_answer: no backup policy, oracle answering disabled\n");
		return;
	}

	ksu_write_op = (ksu_write_op_fn *)kallsyms_lookup_retry("write_op");
	ksu_string_to_context =
		(int (*)(struct policydb *, struct sidtab *, const char *, struct context *, u32))
			kallsyms_lookup_retry("string_to_context_struct");
	ksu_context_to_string =
		(int (*)(struct policydb *, struct context *, char **, u32 *))
			kallsyms_lookup_retry("context_struct_to_string");
	ksu_compute_av =
		(void (*)(struct policydb *, struct context *, struct context *, u16,
			  struct av_decision *, struct extended_perms *))
			kallsyms_lookup_retry("context_struct_compute_av");

	if (!ksu_write_op || !ksu_string_to_context || !ksu_context_to_string || !ksu_compute_av) {
		pr_warn("sepol_answer: helpers missing (write_op=%px ctx=%px str=%px av=%px)\n",
			ksu_write_op, ksu_string_to_context, ksu_context_to_string, ksu_compute_av);
		return;
	}

	ksu_orig_context_write = ksu_write_op[KSU_SEL_CONTEXT];
	ksu_orig_access_write = ksu_write_op[KSU_SEL_ACCESS];

	fn = ksu_answer_write_context;
	if (ksu_poke_ro(&ksu_write_op[KSU_SEL_CONTEXT], &fn, sizeof(fn))) {
		pr_err("sepol_answer: context slot poke failed\n");
		return;
	}
	fn = ksu_answer_write_access;
	if (ksu_poke_ro(&ksu_write_op[KSU_SEL_ACCESS], &fn, sizeof(fn))) {
		pr_err("sepol_answer: access slot poke failed\n");
		return;
	}

	pr_info("sepol_answer: oracle answering installed (orig ctx=%px access=%px)\n",
		ksu_orig_context_write, ksu_orig_access_write);
}
