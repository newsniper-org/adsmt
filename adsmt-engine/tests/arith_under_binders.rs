// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors

//! Linear-arithmetic canonicalisation must reach under binders.
//!
//! `goal: ∀x:Int. g(x + 0) = g(x)` (g uninterpreted) came back `sat`.
//! `Solver::normalize_arith` (5fe25c3) only recursed through applications,
//! ran before NNF + Skolemization, and never saw quantifier instances. It now
//! descends under `λ`, runs again after Skolemization, and canonicalises every
//! instance; non-arithmetic integer sub-terms are atoms.

use std::sync::Arc;

use adsmt_core::{Kind, Term, Type, Var};
use adsmt_engine::{SatResult, Solver};

fn int_ty() -> Type {
    Type::const_("Int", Kind::Type)
}

fn fun1(name: &str) -> Term {
    Term::const_(name, Type::fun(int_ty(), int_ty()).unwrap())
}

fn op(name: &str, a: Term, b: Term) -> Term {
    let ft = Type::fun(int_ty(), Type::fun(int_ty(), int_ty()).unwrap()).unwrap();
    Term::app(Term::app(Term::const_(name, ft), a).unwrap(), b).unwrap()
}

fn lit(k: i64) -> Term {
    Term::const_(&k.to_string(), int_ty())
}

fn bound(name: &str) -> (Var, Term) {
    let v = Var { name: name.to_owned(), ty: int_ty() };
    let t = Term::Var(Arc::new(v.clone()));
    (v, t)
}

fn app(f: &Term, x: Term) -> Term {
    Term::app(f.clone(), x).unwrap()
}

#[test]
fn add_zero_under_a_forall_goal() {
    let g = fun1("g");
    let (x, xt) = bound("x");
    let body = Term::mk_eq(app(&g, op("+", xt.clone(), lit(0))), app(&g, xt)).unwrap();
    let mut s = Solver::new();
    s.assert_goal_negation(Term::mk_forall(x, body).unwrap());
    let r = s.check_sat();
    assert!(matches!(r, SatResult::Unsat { .. }), "valid goal, got {r:?}");
}

#[test]
fn add_zero_to_an_application_under_a_forall_goal() {
    let g = fun1("g");
    let f = fun1("f");
    let (x, xt) = bound("x");
    let fx = app(&f, xt);
    let body = Term::mk_eq(app(&g, op("+", fx.clone(), lit(0))), app(&g, fx)).unwrap();
    let mut s = Solver::new();
    s.assert_goal_negation(Term::mk_forall(x, body).unwrap());
    let r = s.check_sat();
    assert!(matches!(r, SatResult::Unsat { .. }), "valid goal, got {r:?}");
}

/// A quantified HYPOTHESIS whose body is canonicalised under its binder
/// (`∀x. g(x + 0) = 1`) must meet the ground `g(n) ≠ 1`.
#[test]
fn quantified_hypothesis_is_canonicalised_under_its_binder() {
    let g = fun1("g");
    let n = Term::var("n", int_ty());
    let (x, xt) = bound("x");
    let mut s = Solver::new();
    s.assert(Term::mk_forall(x, Term::mk_eq(app(&g, op("+", xt, lit(0))), lit(1)).unwrap()).unwrap());
    s.assert(Term::mk_not(Term::mk_eq(app(&g, n), lit(1)).unwrap()).unwrap());
    let r = s.check_sat();
    assert!(matches!(r, SatResult::Unsat { .. }), "got {r:?}");
}

/// Control: `∀x. g(x + 1) = g(x)` is not valid; never `unsat`.
#[test]
fn add_one_is_not_identity() {
    let g = fun1("g");
    let (x, xt) = bound("x");
    let body = Term::mk_eq(app(&g, op("+", xt.clone(), lit(1))), app(&g, xt)).unwrap();
    let mut s = Solver::new();
    s.assert_goal_negation(Term::mk_forall(x, body).unwrap());
    let r = s.check_sat();
    assert!(!matches!(r, SatResult::Unsat { .. }), "invalid goal, got {r:?}");
}

/// `∃x. g(x + 0) = g(x) ∧ g(-3) = g(-3 + 0)` is valid. Both equations
/// canonicalise to reflexive ones and fold to `true`, so the negated goal is
/// `∀x. ¬true ∨ ¬true`. The CNF encoder used to leave `¬true` in a disjunct
/// as a literal over a FREE atom named `true`, and answered `sat` by assigning
/// it false.
#[test]
fn folded_reflexive_equations_under_a_binder() {
    let g = fun1("g");
    let (x, xt) = bound("x");
    let a = Term::mk_eq(app(&g, op("+", xt.clone(), lit(0))), app(&g, xt)).unwrap();
    let b = Term::mk_eq(app(&g, lit(-3)), app(&g, op("+", lit(-3), lit(0)))).unwrap();
    let goal = Term::mk_exists(x, Term::mk_and(a, b).unwrap()).unwrap();
    let mut s = Solver::new();
    s.assert_goal_negation(goal);
    let r = s.check_sat();
    assert!(matches!(r, SatResult::Unsat { .. }), "valid goal, got {r:?}");
}

/// Tier 1b: `q(g(m) + m + n) ∧ ∀v. ¬q(v + m)` is refuted at `v := g(m) + n`,
/// which no syntactic match finds once both sums are canonicalised.
#[test]
fn instance_found_modulo_linear_arithmetic() {
    let g = fun1("g");
    let q = Term::const_("q", Type::fun(int_ty(), Type::bool_()).unwrap());
    let n = Term::var("n", int_ty());
    let m = Term::var("m", int_ty());
    let (v, vt) = bound("v");
    let mut s = Solver::new();
    s.assert(app(&q, op("+", op("+", n, app(&g, m.clone())), m.clone())));
    s.assert(
        Term::mk_forall(v, Term::mk_not(app(&q, op("+", vt, m))).unwrap()).unwrap(),
    );
    let r = s.check_sat();
    assert!(matches!(r, SatResult::Unsat { .. }), "got {r:?}");
}
