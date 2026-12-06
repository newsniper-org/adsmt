// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors

//! Per-symbol RANGE AXIOMS for `Nat`/`WNat`-valued selectors and functions
//! applied under a binder (`adsmt_ir_lower::Lowered::range_axioms`).
//!
//! The lowering cannot hoist `v(y) ≥ 1` out of `forall y`, so it states the
//! kernel's typing of the symbol instead — `∀d. v(d) ≥ 1`, or for a function
//! `∀x̄. (⋀ guards of Nat/WNat params) ⇒ f(x̄) ≥ 1` — once per symbol, rather
//! than flagging the goal (`bound_skipped`) and refusing its `sat`.
//!
//! What is checked here:
//! * the axiom SHAPES (selector unguarded, function guarded exactly on its
//!   refinement-sorted parameters) and that no goal is flagged any more;
//! * the axioms are USED: goals that need them come back `unsat` natively;
//! * a wrong `sat` the old downgrade prevented does not come back (the
//!   `cvc5 = unsat, f311df75 = sat` rows of the binder differential);
//! * an `unsat` resting on an axiom has the axiom (or its instance) marked as
//!   a lowering CONVENTION in its certificate, and the trust header says so.

use adsmt_core::Term;
use adsmt_ir_lower::{lower_with_triggers, lower_with_triggers_from, Lowered};
use adsmt_ir_lukb::{elaborate, LuKbOutputMode, TriState};
use adsmt_lukb_driver::{solve, solve_with_certificates};

fn lowered(src: &str) -> (Lowered, Lowered) {
    let e = elaborate(src).unwrap_or_else(|err| panic!("{src}\n{err}"));
    let h = lower_with_triggers(&e.env, &e.hypotheses, &e.triggers).expect("hyps lower");
    let g = lower_with_triggers_from(&e.env, &e.goals, &e.triggers, h.next_fresh)
        .expect("goals lower");
    (h, g)
}

/// The single range axiom of a lowering (goal side), with its binders.
fn the_axiom(src: &str) -> (Vec<adsmt_core::Var>, Term) {
    let (h, g) = lowered(src);
    assert!(!g.bound_skipped_any() && !h.bound_skipped_any(), "nothing skipped: {src}");
    let all: Vec<Term> = h.range_axioms.into_iter().chain(g.range_axioms).collect();
    assert_eq!(all.len(), 1, "one axiom per symbol: {all:?}");
    let mut t = all[0].clone();
    let mut vars = Vec::new();
    while let Some((v, b)) = t.dest_forall() {
        vars.push(v);
        t = b;
    }
    (vars, t)
}

fn verdict(src: &str) -> TriState {
    solve(src).collapse()
}

#[test]
fn a_selector_axiom_is_unguarded() {
    let (vars, body) = the_axiom("data P = mk(v: Nat, w: WNat) | z\ngoal: forall y: P. v(y) >= 1\n");
    assert_eq!(vars.len(), 1);
    assert!(body.dest_imp().is_none(), "a selector is total: no guard: {body}");
    let s = format!("{body:?}");
    assert!(s.contains("\">=\"") && s.contains("!sel0.mk") && s.contains("\"1\""), "{s}");
}

#[test]
fn a_wnat_selector_axiom_states_zero() {
    let (_, body) = the_axiom("data P = mk(v: Nat, w: WNat) | z\ngoal: forall y: P. w(y) >= 0\n");
    let s = format!("{body:?}");
    assert!(s.contains("!sel1.mk") && s.contains("\"0\""), "{s}");
}

#[test]
fn a_function_axiom_is_guarded_only_on_refinement_parameters() {
    // Int parameter: no guard.
    let (vars, body) = the_axiom("fn f(x: Int): Nat\ngoal: forall y: Int. f(y) >= 1\n");
    assert_eq!(vars.len(), 1);
    assert!(body.dest_imp().is_none(), "an Int parameter has no guard: {body}");
    // Nat parameter: guarded by `x ≥ 1`.
    let (vars, body) = the_axiom("fn h(x: Nat): Nat\ngoal: forall y: Nat. h(y) >= 1\n");
    assert_eq!(vars.len(), 1);
    let (guard, concl) = body.dest_imp().expect("a Nat parameter is guarded");
    assert!(format!("{guard:?}").contains("\"1\""), "{guard:?}");
    assert!(format!("{concl:?}").contains("\"h\""), "{concl:?}");
    // Mixed: (Int, WNat) → one guard, on the second parameter only.
    let (vars, body) = the_axiom("fn k(x: Int, y: WNat): Nat\ngoal: forall a: Int. forall b: WNat. k(a, b) >= 1\n");
    assert_eq!(vars.len(), 2);
    let (guard, _) = body.dest_imp().expect("the WNat parameter is guarded");
    assert!(guard.dest_and().is_none(), "exactly one guard: {guard}");
    assert!(format!("{guard:?}").contains(&format!("{:?}", vars[1].name)), "{guard:?}");
}

#[test]
fn a_nested_selector_gets_one_axiom_per_symbol() {
    // `hd(tl(y))`: `hd` is Nat-valued (axiom); `tl` is L-valued (none).
    let (vars, body) =
        the_axiom("data L = nil | cons(hd: Nat, tl: L)\ngoal: forall y: L. hd(tl(y)) >= 1\n");
    assert_eq!(vars.len(), 1);
    assert!(format!("{body:?}").contains("!sel0.cons"), "{body:?}");
}

#[test]
fn the_axioms_decide_goals_that_need_them() {
    for src in [
        "data P = mk(v: Nat, w: WNat) | z\ngoal: forall y: P. v(y) >= 1\n",
        "data P = mk(v: Nat, w: WNat) | z\ngoal: forall y: P. w(y) >= 0\n",
        "data P = mk(v: Nat, w: WNat) | z\ngoal: forall y: P. v(y) != 0\n",
        "data L = nil | cons(hd: Nat, tl: L)\ngoal: forall y: L. hd(tl(y)) >= 1\n",
        "fn f(x: Int): Nat\ngoal: forall x: Int. f(x) >= 1\n",
        "fn h(x: Nat): Nat\ngoal: forall x: Nat. h(x) >= 1\n",
        "fn k(x: Int, y: Int): Nat\ngoal: forall x: Int. k(x, x) >= 1\n",
    ] {
        assert_eq!(verdict(src), TriState::Unsat, "the range axiom proves it:\n{src}");
    }
}

/// Rows of the binder differential where cvc5 says `unsat` and the build
/// before any binder handling said `sat`: the wrong answers the downgrade
/// stopped. They must not come back now that the downgrade is gone.
#[test]
fn the_wrong_sats_the_downgrade_stopped_stay_away() {
    for src in [
        "data P = mk(v: Nat, w: WNat) | z\ngoal: exists y: P. v(y) != 1\n",
        "data P = mk(v: Nat, w: WNat) | z\ngoal: exists y: P. w(y) != 0\n",
        "data L = nil | cons(hd: Nat, tl: L)\ngoal: exists y: L. hd(y) != 2\n",
        "fn f(x: Int): Nat\ngoal: forall y: Int. f(y) = 0 - 3 ==> false\n",
        "fn f(x: Int): Nat\nfn g(x: Int): WNat\naxiom: exists y: Int. not ((f(y) + g(y)) != 0)\ngoal: false\n",
        "fn f(x: Int): Nat\ngoal: forall y: Int. f(y) != 0\n",
        "data P = mk(v: Nat, w: WNat) | z\ngoal: forall y: P. v(y) != 0\n",
    ] {
        assert_ne!(verdict(src), TriState::Sat, "a countermodel to a valid goal:\n{src}");
    }
}

#[test]
fn a_convention_premise_is_marked_in_the_certificate() {
    let src = "data P = mk(v: Nat, w: WNat) | z\ngoal: forall y: P. v(y) >= 1\n";
    let out = solve_with_certificates(src, LuKbOutputMode::Z3Compatible);
    assert_eq!(out.certificates.len(), 1, "discharged with a certificate");
    let cert = &out.certificates[0].certificate;
    assert!(!cert.conventions.is_empty(), "the axiom's instance is a convention premise");
    let rep = cert.recheck().expect("re-checks");
    assert_eq!(rep.conventions(), cert.conventions.len());
    let (_, _, assumed) = rep.trust_counts();
    assert_eq!(assumed, 0, "no USER-supplied assumption");
    let header = adsmt_cert::recheck::trust_summary(cert, "--");
    assert!(header.contains("LOWERING-CONVENTION premise"), "{header}");
    // A program hypothesis is NOT marked.
    let src = "const c: Int\naxiom: c >= 5\ngoal: c >= 1\n";
    let out = solve_with_certificates(src, LuKbOutputMode::Z3Compatible);
    let cert = &out.certificates[0].certificate;
    assert!(cert.conventions.is_empty(), "a user axiom is not a convention: {:?}", cert.conventions);
}
