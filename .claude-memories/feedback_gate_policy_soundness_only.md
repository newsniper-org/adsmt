---
name: feedback-gate-policy-soundness-only
description: Owner gate policy (2026-10-30) — only soundness is must; perf is a metric with tolerance; every lost answer goes to the owner for per-case review
metadata:
  node_type: memory
  type: feedback
  originSessionId: 5ec69da0-44f6-4502-8273-a98a682a7a55
  modified: 2026-10-30T09:09:56.159Z
---

The owner decided this on 2026-10-30, after asking why fixing one problem kept surfacing another.

**must_fix covers only soundness:**
- WRONG sat/unsat
- an accepted forgery
- a false accept (the checker accepts, and a solver rejects or the delegate is sent text a solver rejects)
- MOREFAITH, or a certificate newly on faith
- a refused genuine certificate
- a red test

**Performance is a metric with a tolerance, not a must.** Default tolerance (my choice, the owner may change it):
- aggregate instruction count on unaffected corpora ≤ +5%
- a single script >2x is reported as information

**A lost answer** (unknown where a baseline answered) is not a must and not auto-fixed. Each case is listed for the owner's review, with:
- the script
- the verdict at every baseline
- z3 and cvc5
- the cause
- the class

The owner decides each case.

**Item 5 (tester-spelled user definitions; the same idea applies to any reading-ambiguity area).** Abstain unconditionally wherever abstaining loses no answer. Every case where abstaining would lose an answer goes to the owner for review. The rule must be static, not tuned to a corpus. Losses are reported grouped by class, with the full per-case list attached.

The owner approved these conditions on 2026-10-30:
- The rule is a static shape rule. Only self-evidently safe shapes are exempt, e.g. a body that is exactly `((_ is C) v)`.
- Losses are reported per class: representative cases and counts, plus the full per-case list.
- The owner decides each class. Only approved classes are reopened.

**Budget raises recovering an owner-reviewed lost answer** (owner, 2026-10-30):
- Raise only very limitedly: the smallest raise that works, work-counted, absolute cap kept.
- Always re-measure in full.
- Tune only if the baseline's answer is proven correct; otherwise leave it.

**Why:** loss-0 gates against several baselines, together with budget-edge nondeterminism, never converge. Answer-recovery pressure is what opened new unsound routes, e.g. 857beae5 → the fr1 WRONG, and fd6f6eaa → certificates on faith.

**How to apply:**
- Verifier prompts list lost answers under `lost_for_owner_review`, not `must_fix`.
- Fixers do not open new sat/unsat routes to recover answers unless the owner has approved that class.

Related: [[feedback-empirical-adversarial-review]], [[feedback-name-collision-bug-class]].
