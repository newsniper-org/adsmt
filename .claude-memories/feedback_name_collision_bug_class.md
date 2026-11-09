---
name: feedback-name-collision-bug-class
description: A rule keyed on a symbol's NAME instead of the term's SORT is a false-verdict bug class; the differential that finds it must GENERATE collisions
metadata:
  type: feedback
---

A structural rule that decides "is this a constructor application" (or a
selector, or a tester) from the head SYMBOL NAME is wrong, and wrong in the
false-`unsat` direction. SMT-LIB requires a selector name to be distinct only
inside its own datatype group, so a selector of one sort may be spelled exactly
like a constructor of another — and both faces accept it.

**Why:** the misread term feeds acyclicity and injectivity, which then derive
equalities and containment edges nothing entailed. Measured 2026-09-08: 35 false
`unsat`s per 2000 collision-shaped queries, on rules that had passed three
separate randomized differentials.

**How to apply:**

1. Key on `t.type_of()` — the declaration governing the TERM's sort — never on a
   name scan across declarations. `3390762` fixed one call site this way;
   `f1e0614` had to fix four more, including an injectivity rule with no check
   of any kind. Grep for the destructor, not for the symptom.
2. The sort alone is not always enough. A selector can be spelled like a
   constructor OF THE SORT IT RETURNS, and then the name and the sort both
   agree. Two further discriminators, and BOTH are needed: the recorded ARITY
   (only a declaration recording a POSITIVE arity may speak — a default `0`
   carries no information and must not be read as a mismatch), and BEING A
   SELECTOR OF THE ARGUMENT'S SORT (which catches the case arity cannot, a
   nullary constructor colliding with a unary selector).
3. **A differential that does not GENERATE name collisions will not find any of
   this.** `adsmt-delegate/corpus-triage/dt_collision_gen.py` exists for that;
   `dt_gen.py` is the neutral control. Score NEWLY-INTRODUCED false unsats
   against the baseline, not the raw count.
4. A term the theory SYNTHESISES must be spelled the way the producing face
   spells one, or it is a different hash-consed term and congruence never
   relates it. The two faces disagree: the SMT-LIB converter makes every
   non-constructor identifier a `Var`, the CIC lowering emits selectors as
   `Const`. Copy the spelling off the input.

Same family as [[feedback_pop_scrub_cache_bug_class]] and
[[feedback_hashcons_hot_paths]]: one wrong keying, many call sites.
