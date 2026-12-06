//! Nat/WNat refinement-collapse (`Nat = {x:Int|x≥1}`, `WNat = {x:Int|x≥0}`),
//! driven through direct kernel construction (the SMT-LIB face is flat-sort and
//! has no Nat/WNat — these are lukb/theory carriers). The encoding mirrors the
//! Verus-pre-verified `relativize` (∀→⟹, ∃→∧ guard; injection→identity;
//! free-constant positivity). See docs/design/NAT_WNAT_REFINEMENT_COLLAPSE.md.

use adsmt_core::{Kind, Term as CTerm, Type as CType};
use adsmt_engine::{SatResult, Solver};
use adsmt_ir::{Env, Term, postulate, theory};
use adsmt_ir_lower::lower;

fn nat() -> Term {
    Term::cnst("Nat")
}
fn wnat() -> Term {
    Term::cnst("WNat")
}
fn int_ty() -> CType {
    CType::const_("Int", Kind::Type)
}
fn arith_env() -> Env {
    let mut env = Env::new();
    theory::install_arith(&mut env).expect("install Int/Real + Nat/WNat + injections");
    env
}

/// Lower the goals + drive the real engine to a verdict (the end-to-end
/// "round-trip through the real producer" — the positivity must not merely be
/// *emitted* (shape) but actually *decide* in the solver).
fn verdict(env: &Env, goals: &[Term]) -> SatResult {
    let lowered = lower(env, goals).expect("lowers");
    let sat_unreliable = lowered.bound_skipped_any();
    let mut s = Solver::new();
    for d in lowered.datatypes {
        assert!(s.declare_datatype(d), "engine accepts the datatype declaration");
    }
    // `extra_hyps` are ASSUMPTIONS, so a caller must assert them alongside —
    // the same merge the lu-kb driver does. (They used to arrive inside
    // `goals`, which is what made a goal-only `Nat` constant a false `sat`.)
    for g in lowered.goals.into_iter().chain(lowered.extra_hyps).chain(lowered.range_axioms) {
        s.assert(g);
    }
    match s.check_sat() {
        // A skipped lower bound: the query is weaker than the kernel's, so its
        // `sat` is not a model (see `Lowered::bound_skipped`).
        SatResult::Sat { .. } if sat_unreliable => {
            SatResult::Unknown { reason: "a lower bound under a binder was skipped".into() }
        }
        r => r,
    }
}

/// `c < lo` for a `Nat`/`WNat` constant `c` (built via the injection `c` lowers
/// to identity), i.e. the violated lower bound.
fn lt_lit(env: &mut Env, inj: &str, name: &str, lit: &str) -> Term {
    let v = Term::app(Term::cnst(inj), Term::cnst(name));
    let l = theory::int_literal(env, lit).expect("int literal");
    Term::apps(Term::cnst(theory::INT_LT), [v, l])
}

/// `∀(x:Nat). p x` lowers to `∀(x:Int). (>= x 1) ⟹ (p x)` — the binder collapses
/// to `Int` and gains the `≥1` guard (canonical `(op var literal)` orientation,
/// claimed directly by LinArith) as an *implication* antecedent.
#[test]
fn forall_nat_gets_an_implication_guard() {
    let mut env = arith_env();
    postulate(&mut env, "p", Term::arrow(nat(), Term::prop())).unwrap();
    let goal = Term::pi(nat(), Term::app(Term::cnst("p"), Term::bound(0)));

    let l = lower(&env, &[goal]).expect("lowers");
    assert_eq!(l.goals.len(), 1);
    assert!(l.extra_hyps.is_empty(), "no free Nat consts → no extra hypothesis");
    let (v, body) = l.goals[0].dest_forall().expect("a ∀");
    assert_eq!(v.ty, int_ty(), "the Nat binder collapsed to Int");
    let (hyp, _concl) = body.dest_imp().expect("∀ guard is an implication");
    let s = format!("{hyp:?}");
    assert!(s.contains("\">=\"") && s.contains("\"1\""), "Nat guard is `x >= 1`: {s}");
}

/// `∀(x:WNat). p x` uses the `≥0` guard (`WNat` admits 0).
#[test]
fn forall_wnat_uses_zero_lower_bound() {
    let mut env = arith_env();
    postulate(&mut env, "p", Term::arrow(wnat(), Term::prop())).unwrap();
    let goal = Term::pi(wnat(), Term::app(Term::cnst("p"), Term::bound(0)));

    let l = lower(&env, &[goal]).expect("lowers");
    let (v, body) = l.goals[0].dest_forall().expect("a ∀");
    assert_eq!(v.ty, int_ty());
    let (hyp, _) = body.dest_imp().expect("guard");
    let s = format!("{hyp:?}");
    assert!(s.contains("\">=\"") && s.contains("\"0\""), "WNat guard is `x >= 0`: {s}");
}

/// The injection `nat2int` is the identity inclusion: `nat2int(c)` lowers to just
/// `c` (a free Int Var), NOT an opaque `nat2int` application — so LinArith sees a
/// bare arith variable. And the free Nat constant `c` contributes its `≥1`
/// positivity as a top-level hypothesis (else the sort-collapse is a false-sat).
#[test]
fn nat2int_is_identity_and_free_const_gets_positivity() {
    let mut env = arith_env();
    postulate(&mut env, "c", nat()).unwrap();
    postulate(&mut env, "q", Term::arrow(Term::cnst("Int"), Term::prop())).unwrap();
    // goal: q (nat2int c)
    let goal = Term::app(
        Term::cnst("q"),
        Term::app(Term::cnst("nat2int"), Term::cnst("c")),
    );

    let l = lower(&env, &[goal]).expect("lowers");
    // The positivity is a HYPOTHESIS. It must NOT be a second goal — the
    // driver runs each goal as its own obligation, so `c >= 1` sitting there
    // became a thing to prove and `c = 0` refuted it (verus-fork P0).
    assert_eq!(l.goals.len(), 1, "the lowered goal, and only it");
    assert_eq!(l.extra_hyps.len(), 1, "the free Nat const's positivity");
    let main = format!("{:?}", l.goals[0]);
    assert!(!main.contains("nat2int"), "nat2int erased to the identity: {main}");
    assert!(main.contains("\"q\"") && main.contains("\"c\""), "q applied to the bare c: {main}");
    let hyp = format!("{:?}", l.extra_hyps[0]);
    assert!(
        hyp.contains("\">=\"") && hyp.contains("\"1\"") && hyp.contains("\"c\""),
        "positivity `c >= 1`: {hyp}"
    );
}

/// `∃(x:Nat). p x` lowers to `∃(x:Int). (>= x 1) ∧ (p x)` — the guard is a
/// *conjunction* (the soundness-critical polarity: a `⟹` here would let an
/// out-of-domain witness satisfy it, a false-sat).
#[test]
fn exists_nat_gets_a_conjunction_guard() {
    let mut env = arith_env();
    postulate(&mut env, "p", Term::arrow(nat(), Term::prop())).unwrap();
    // `exists : Π(A:Type0). (A → Prop) → Prop`.
    let exists_ty = Term::pi(
        Term::type_(0),
        Term::arrow(Term::arrow(Term::bound(0), Term::prop()), Term::prop()),
    );
    postulate(&mut env, "exists", exists_ty).unwrap();
    // goal: (exists Nat (λ(x:Nat). p x))
    let goal = Term::apps(
        Term::cnst("exists"),
        [nat(), Term::lam(nat(), Term::app(Term::cnst("p"), Term::bound(0)))],
    );

    let l = lower(&env, &[goal]).expect("lowers");
    let (v, body) = l.goals[0].dest_exists().expect("an ∃");
    assert_eq!(v.ty, int_ty(), "the Nat binder collapsed to Int");
    let (guard, _rest) = body.dest_and().expect("∃ guard is a conjunction (not an implication)");
    let s = format!("{guard:?}");
    assert!(s.contains("\">=\"") && s.contains("\"1\""), "Nat guard is `x >= 1`: {s}");
}

/// A GENERAL inline refinement `{v:Int | q v}` in a universal — encoded in CIC as
/// `Π(x:Int). q(x) → P(x)` — already lowers to `∀(x:Int). q(x) ⟹ P(x)` via the
/// EXISTING proof-binder path. So an arbitrary concrete refinement needs NO new
/// lowering code (the relativization is the proof-binder `⟹`); Nat/WNat are just
/// the named-sort special case where the predicate is implicit in the sort.
#[test]
fn inline_refinement_lowers_to_a_guard_via_the_proof_binder() {
    let mut env = arith_env();
    postulate(&mut env, "q", Term::arrow(Term::cnst("Int"), Term::prop())).unwrap();
    postulate(&mut env, "p", Term::arrow(Term::cnst("Int"), Term::prop())).unwrap();
    // ∀(x : {v:Int | q v}). p x   ≡   Π(x:Int). q x → p x
    let goal = Term::pi(
        Term::cnst("Int"),
        Term::arrow(
            Term::app(Term::cnst("q"), Term::bound(0)),
            Term::app(Term::cnst("p"), Term::bound(0)),
        ),
    );
    let l = lower(&env, &[goal]).expect("lowers");
    let (v, body) = l.goals[0].dest_forall().expect("a ∀ over Int");
    assert_eq!(v.ty, int_ty(), "the refinement's base sort");
    let (hyp, concl) = body.dest_imp().expect("the refinement predicate is the ⟹ guard");
    assert!(format!("{hyp:?}").contains("\"q\""), "guard is q(x)");
    assert!(format!("{concl:?}").contains("\"p\""), "conclusion is p(x)");
}

/// A free `Nat` constant referenced twice contributes its positivity hypothesis
/// exactly once (dedup).
#[test]
fn positivity_hypothesis_is_deduplicated() {
    let mut env = arith_env();
    postulate(&mut env, "c", nat()).unwrap();
    postulate(&mut env, "r", Term::arrow(nat(), Term::arrow(nat(), Term::prop()))).unwrap();
    // goal: r c c  — c appears twice
    let goal = Term::apps(Term::cnst("r"), [Term::cnst("c"), Term::cnst("c")]);

    let l = lower(&env, &[goal]).expect("lowers");
    assert_eq!(l.goals.len(), 1, "one goal");
    assert_eq!(l.extra_hyps.len(), 1, "a single positivity hypothesis for c");
}

// ── #338: positivity actually DECIDES in the solving path ────────────────
// The shape tests above prove the `≥lo` guard is *emitted*; these prove it
// reaches the engine and *decides* — the synthesized positivity drives a LIA
// conflict (else the sort-collapse leaves the bound un-decided / a false-sat).

/// `c : Nat ∧ c < 1` is **unsat**: the synthesized `c ≥ 1` contradicts `c < 1`
/// in LinArith. Before the canonical-orientation fix this returned `Unknown`
/// (the `(<= 1 c)` literal-on-the-left atom was not claimed by the bare solver).
#[test]
fn nat_positivity_drives_an_unsat_verdict() {
    let mut env = arith_env();
    postulate(&mut env, "c", nat()).unwrap();
    let g = lt_lit(&mut env, theory::NAT2INT, "c", "1");
    assert!(matches!(verdict(&env, &[g]), SatResult::Unsat { .. }), "Nat ⟹ c≥1 vs c<1");
}

/// `d : WNat ∧ d < 0` is **unsat**: the synthesized `d ≥ 0` contradicts `d < 0`.
#[test]
fn wnat_positivity_drives_an_unsat_verdict() {
    let mut env = arith_env();
    postulate(&mut env, "d", wnat()).unwrap();
    let g = lt_lit(&mut env, theory::WNAT2INT, "d", "0");
    assert!(matches!(verdict(&env, &[g]), SatResult::Unsat { .. }), "WNat ⟹ d≥0 vs d<0");
}

/// `c : Nat ∧ c < 2` stays **sat** (`c = 1`) — the positivity does not
/// over-constrain into a spurious unsat (the soundness companion to the bound).
#[test]
fn nat_positivity_does_not_over_constrain() {
    let mut env = arith_env();
    postulate(&mut env, "c", nat()).unwrap();
    let g = lt_lit(&mut env, theory::NAT2INT, "c", "2");
    assert!(matches!(verdict(&env, &[g]), SatResult::Sat { .. }), "Nat ⟹ c≥1 ∧ c<2 sat (c=1)");
}

// ── the closed carrier operators and the Real injections ────────────────
// `Nat` and `WNat` are closed under `+` and `*`, so each has its own
// `Nat.add`/`Nat.mul`/`WNat.add`/`WNat.mul`. After the collapse their operands
// are `Int`-sorted, and the operator must mean exactly what `Int.add`/`Int.mul`
// means on the injected operands — the SAME core term, not an equivalent one.

/// `lhs ≥ lit` at `Int`.
fn ge_lit(env: &mut Env, lhs: Term, lit: &str) -> Term {
    let l = theory::int_literal(env, lit).expect("int literal");
    Term::apps(Term::cnst(theory::INT_GE), [lhs, l])
}

/// A free lowered `Int` variable (what a `Nat`/`WNat`/`Int` constant becomes).
fn cvar(name: &str) -> CTerm {
    CTerm::var(name, int_ty())
}

/// `(op a b)` over `Int` operands with result sort `res`.
fn cbin(op: &str, a: CTerm, b: CTerm, res: CType) -> CTerm {
    let ty = CType::fun(int_ty(), CType::fun(int_ty(), res).unwrap()).unwrap();
    CTerm::app(CTerm::app(CTerm::const_(op, ty), a).unwrap(), b).unwrap()
}

/// The carrier lower bound `(>= v lo)` in the orientation the lowering emits.
fn bound(v: CTerm, lo: &str) -> CTerm {
    cbin(">=", v, CTerm::const_(lo, int_ty()), CType::bool_())
}

/// The four closed operators: carrier, its injection into `Int`, the closed
/// operator, the `Int` operator, the engine operator, the carrier lower bound.
const CLOSED_OPS: [(&str, &str, &str, &str, &str, &str); 4] = [
    ("Nat", theory::NAT2INT, theory::NAT_ADD, theory::INT_ADD, "+", "1"),
    ("Nat", theory::NAT2INT, theory::NAT_MUL, theory::INT_MUL, "*", "1"),
    ("WNat", theory::WNAT2INT, theory::WNAT_ADD, theory::INT_ADD, "+", "0"),
    ("WNat", theory::WNAT2INT, theory::WNAT_MUL, theory::INT_MUL, "*", "0"),
];

/// `Nat.add a b` lowers to exactly the term `Int.add (nat2int a) (nat2int b)`
/// lowers to (and likewise for the other three), for free constants.
#[test]
fn closed_carrier_operators_lower_to_the_int_operator_term() {
    for (carrier, inj, closed_op, int_op, engine_op, _) in CLOSED_OPS {
        let mut env = arith_env();
        postulate(&mut env, "a", Term::cnst(carrier)).unwrap();
        postulate(&mut env, "b", Term::cnst(carrier)).unwrap();
        let (a, b) = (Term::cnst("a"), Term::cnst("b"));
        let up = |t: Term| Term::app(Term::cnst(inj), t);
        let closed = up(Term::apps(Term::cnst(closed_op), [a.clone(), b.clone()]));
        let at_int = Term::apps(Term::cnst(int_op), [up(a), up(b)]);
        let g_closed = ge_lit(&mut env, closed, "7");
        let g_int = ge_lit(&mut env, at_int, "7");

        let l_closed = lower(&env, &[g_closed]).expect("lowers");
        let l_int = lower(&env, &[g_int]).expect("lowers");
        assert!(
            l_closed.goals[0] == l_int.goals[0],
            "`{closed_op}`: {:?}\n  vs `{int_op}`: {:?}",
            l_closed.goals[0],
            l_int.goals[0]
        );
        let want = cbin(
            ">=",
            cbin(engine_op, cvar("a"), cvar("b"), int_ty()),
            CTerm::const_("7", int_ty()),
            CType::bool_(),
        );
        assert!(l_closed.goals[0] == want, "`{closed_op}`: {:?}", l_closed.goals[0]);
    }
}

/// The same identity under binders: `∀(x y : S). inj (S.op x y) ≥ 7` and
/// `∀(x y : S). Int.op (inj x) (inj y) ≥ 7` lower to one term, guards included,
/// and neither adds a top-level hypothesis (nothing in them is closed).
#[test]
fn closed_carrier_operators_lower_to_the_int_operator_term_under_binders() {
    for (carrier, inj, closed_op, int_op, _, _) in CLOSED_OPS {
        let mut env = arith_env();
        let s = Term::cnst(carrier);
        let up = |t: Term| Term::app(Term::cnst(inj), t);
        let (x, y) = (Term::bound(1), Term::bound(0));
        let closed = up(Term::apps(Term::cnst(closed_op), [x.clone(), y.clone()]));
        let at_int = Term::apps(Term::cnst(int_op), [up(x), up(y)]);
        let all = |body: Term| Term::pi(s.clone(), Term::pi(s.clone(), body));
        let g_closed = all(ge_lit(&mut env, closed, "7"));
        let g_int = all(ge_lit(&mut env, at_int, "7"));

        let l_closed = lower(&env, &[g_closed]).expect("lowers");
        let l_int = lower(&env, &[g_int]).expect("lowers");
        assert!(
            l_closed.goals[0] == l_int.goals[0],
            "`{closed_op}`: {:?}\n  vs `{int_op}`: {:?}",
            l_closed.goals[0],
            l_int.goals[0]
        );
        assert!(l_closed.extra_hyps.is_empty(), "`{closed_op}`: {:?}", l_closed.extra_hyps);
        assert!(l_int.extra_hyps.is_empty(), "`{int_op}`: {:?}", l_int.extra_hyps);
    }
}

/// A CLOSED sum or product is a term of the carrier, so it carries the
/// carrier's lower bound as a hypothesis, next to its operands' own bounds —
/// exactly `a ≥ lo`, `b ≥ lo`, `a ∘ b ≥ lo` (owner decision 2026-12-03,
/// provisional: the sum's bound is linear in the operands', but the native
/// engine does not derive it through nested sums).
#[test]
fn a_closed_sum_or_product_carries_the_carrier_lower_bound() {
    for (carrier, _, closed_op, _, engine_op, lo) in CLOSED_OPS {
        let mut env = arith_env();
        let s = Term::cnst(carrier);
        postulate(&mut env, "a", s.clone()).unwrap();
        postulate(&mut env, "b", s.clone()).unwrap();
        postulate(&mut env, "q", Term::arrow(s, Term::prop())).unwrap();
        // goal: q (S.op a b)
        let goal = Term::app(
            Term::cnst("q"),
            Term::apps(Term::cnst(closed_op), [Term::cnst("a"), Term::cnst("b")]),
        );
        let l = lower(&env, &[goal]).expect("lowers");
        let result = cbin(engine_op, cvar("a"), cvar("b"), int_ty());
        let want = vec![bound(cvar("a"), lo), bound(cvar("b"), lo), bound(result, lo)];
        assert_eq!(l.extra_hyps.len(), want.len(), "`{closed_op}`: {:?}", l.extra_hyps);
        for w in &want {
            assert!(l.extra_hyps.contains(w), "`{closed_op}`: missing {w:?} in {:?}", l.extra_hyps);
        }
    }
}

/// The bound is the CARRIER's: a `WNat` product gets `≥ 0`, never `Nat`'s `≥ 1`
/// (`0 * 0 = 0` is a `WNat`).
#[test]
fn a_wnat_product_is_not_given_the_nat_bound() {
    let mut env = arith_env();
    postulate(&mut env, "a", wnat()).unwrap();
    postulate(&mut env, "b", wnat()).unwrap();
    postulate(&mut env, "q", Term::arrow(wnat(), Term::prop())).unwrap();
    let goal = Term::app(
        Term::cnst("q"),
        Term::apps(Term::cnst(theory::WNAT_MUL), [Term::cnst("a"), Term::cnst("b")]),
    );
    let l = lower(&env, &[goal]).expect("lowers");
    let product = cbin("*", cvar("a"), cvar("b"), int_ty());
    assert!(l.extra_hyps.contains(&bound(product.clone(), "0")), "{:?}", l.extra_hyps);
    assert!(!l.extra_hyps.contains(&bound(product, "1")), "{:?}", l.extra_hyps);
    for h in &l.extra_hyps {
        assert!(!format!("{h:?}").contains("\"1\""), "no `≥ 1` anywhere: {h:?}");
    }
}

/// One lowered term, two carrier readings. For `a b : Nat`,
/// `WNat.mul (nat2wnat a) (nat2wnat b)` and `Nat.mul a b` both lower to
/// `(* a b)`. Each reading's bound must be recorded, in either order: with the
/// dedup keyed on the lowered term alone, the `WNat` reading coming first left
/// only `(* a b) ≥ 0` and dropped `Nat`'s `≥ 1` (a lost answer, never a wrong
/// one — both bounds are true).
#[test]
fn two_carrier_readings_of_one_lowered_term_each_keep_their_bound() {
    for nat_first in [true, false] {
        let mut env = arith_env();
        postulate(&mut env, "a", nat()).unwrap();
        postulate(&mut env, "b", nat()).unwrap();
        postulate(&mut env, "q", Term::arrow(nat(), Term::prop())).unwrap();
        postulate(&mut env, "r", Term::arrow(wnat(), Term::prop())).unwrap();
        let (a, b) = (Term::cnst("a"), Term::cnst("b"));
        let up = |t: Term| Term::app(Term::cnst(theory::NAT2WNAT), t);
        // q (Nat.mul a b)
        let as_nat = Term::app(
            Term::cnst("q"),
            Term::apps(Term::cnst(theory::NAT_MUL), [a.clone(), b.clone()]),
        );
        // r (WNat.mul (nat2wnat a) (nat2wnat b))
        let as_wnat = Term::app(
            Term::cnst("r"),
            Term::apps(Term::cnst(theory::WNAT_MUL), [up(a), up(b)]),
        );
        let goals = if nat_first { [as_nat, as_wnat] } else { [as_wnat, as_nat] };
        let l = lower(&env, &goals).expect("lowers");
        let product = cbin("*", cvar("a"), cvar("b"), int_ty());
        assert!(
            l.extra_hyps.contains(&bound(product.clone(), "1")),
            "nat_first={nat_first}: the Nat reading's `≥ 1` is missing: {:?}",
            l.extra_hyps
        );
        assert!(
            l.extra_hyps.contains(&bound(product, "0")),
            "nat_first={nat_first}: the WNat reading's `≥ 0` is missing: {:?}",
            l.extra_hyps
        );
    }
}

/// Under a binder NOTHING is hoisted: a top-level hypothesis mentioning the
/// binder's variable would be about a different, free variable.
#[test]
fn a_sum_under_a_binder_adds_no_top_level_hypothesis() {
    let mut env = arith_env();
    postulate(&mut env, "q", Term::arrow(nat(), Term::prop())).unwrap();
    // ∀(x : Nat). q (Nat.mul x x)
    let goal = Term::pi(
        nat(),
        Term::app(
            Term::cnst("q"),
            Term::apps(Term::cnst(theory::NAT_MUL), [Term::bound(0), Term::bound(0)]),
        ),
    );
    let l = lower(&env, &[goal]).expect("lowers");
    assert!(l.extra_hyps.is_empty(), "{:?}", l.extra_hyps);
    let (_, body) = l.goals[0].dest_forall().expect("a ∀");
    let (guard, _) = body.dest_imp().expect("the binder's own guard");
    let s = format!("{guard:?}");
    assert!(s.contains("\">=\"") && s.contains("\"1\""), "`x >= 1`: {s}");
}

/// The closure bound DECIDES: for `a b : Nat`, `a * b < 1` is **unsat**
/// (z3 agrees on `a ≥ 1 ∧ b ≥ 1 ∧ a·b < 1`). The lowering states `a·b ≥ 1`
/// outright, so this does not depend on the engine's nonlinear reasoning.
#[test]
fn a_nat_product_below_one_is_unsat() {
    let mut env = arith_env();
    postulate(&mut env, "a", nat()).unwrap();
    postulate(&mut env, "b", nat()).unwrap();
    let product = Term::app(
        Term::cnst(theory::NAT2INT),
        Term::apps(Term::cnst(theory::NAT_MUL), [Term::cnst("a"), Term::cnst("b")]),
    );
    let one = theory::int_literal(&mut env, "1").unwrap();
    let g = Term::apps(Term::cnst(theory::INT_LT), [product, one]);
    assert!(matches!(verdict(&env, &[g]), SatResult::Unsat { .. }), "a·b ≥ 1 vs a·b < 1");
}

/// …and it does not over-constrain: for `a b : WNat`, `a + b < 1` is
/// satisfiable (`a = b = 0`), so it must NOT come back unsat.
#[test]
fn a_wnat_sum_below_one_is_not_unsat() {
    let mut env = arith_env();
    postulate(&mut env, "a", wnat()).unwrap();
    postulate(&mut env, "b", wnat()).unwrap();
    let sum = Term::app(
        Term::cnst(theory::WNAT2INT),
        Term::apps(Term::cnst(theory::WNAT_ADD), [Term::cnst("a"), Term::cnst("b")]),
    );
    let one = theory::int_literal(&mut env, "1").unwrap();
    let g = Term::apps(Term::cnst(theory::INT_LT), [sum, one]);
    assert!(!matches!(verdict(&env, &[g]), SatResult::Unsat { .. }), "a = b = 0 is a model");
}

/// `nat2real x` / `wnat2real x` lower to exactly the term `int2real (inj x)`
/// lowers to. They are kernel DEFINITIONS (`λx. int2real (inj x)`), so this is
/// the lowering's `whnf` δ-unfolding them in ARGUMENT position (under
/// `Real.ge`), not a case of its own. Left as an uninterpreted function the
/// injection would not constrain the image at all.
#[test]
fn the_real_injections_lower_to_the_int_to_real_coercion() {
    for (carrier, to_real, to_int) in [
        ("Nat", theory::NAT2REAL, theory::NAT2INT),
        ("WNat", theory::WNAT2REAL, theory::WNAT2INT),
    ] {
        let mut env = arith_env();
        postulate(&mut env, "a", Term::cnst(carrier)).unwrap();
        let half = theory::real_literal(&mut env, "0.5").unwrap();
        let ge = |lhs: Term| Term::apps(Term::cnst(theory::REAL_GE), [lhs, half.clone()]);
        let direct = ge(Term::app(Term::cnst(to_real), Term::cnst("a")));
        let via_int = ge(Term::app(
            Term::cnst(theory::INT2REAL),
            Term::app(Term::cnst(to_int), Term::cnst("a")),
        ));
        let l_direct = lower(&env, &[direct]).expect("lowers");
        let l_via = lower(&env, &[via_int]).expect("lowers");
        assert!(
            l_direct.goals[0] == l_via.goals[0],
            "`{to_real}`: {:?}\n  vs: {:?}",
            l_direct.goals[0],
            l_via.goals[0]
        );
        let s = format!("{:?}", l_direct.goals[0]);
        assert!(s.contains("\"to_real\"") && !s.contains(to_real), "{s}");
        assert_eq!(l_direct.extra_hyps, l_via.extra_hyps, "the same positivity");
    }
}
