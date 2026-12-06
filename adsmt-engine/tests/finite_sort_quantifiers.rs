// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors

//! Quantifiers over a FINITE (enumeration) sort.
//!
//! `data D = A | B` / `goal: ∃x∃y:D. x ≠ y` came back `sat` — the goal is
//! valid. The negated goal skolemizes to `∀x∀y. x = y`; the instantiation
//! universe held only ground SUBTERMS of the input, `A` and `B` never occur
//! there, so tier 3 fell back to one fresh constant, the instance `k = k` was
//! trivially true, and "no new instances ⇒ sat" answered `sat`. That rule is
//! not a model check.
//!
//! The engine now instantiates a quantifier over a finite sort at EVERY
//! constructor (a directly nested finite prefix is expanded in the same round),
//! and adds `t = C₁ ∨ … ∨ Cₙ` for every ground term of the sort, so a `sat`
//! over such a sort means the body holds at every element.

use std::sync::Arc;

use adsmt_core::{Kind, Term, Type, Var};
use adsmt_engine::{SatResult, Solver};
use adsmt_theory::datatypes::DatatypeDecl;

fn d_ty() -> Type {
    Type::const_("D", Kind::Type)
}

fn int_ty() -> Type {
    Type::const_("Int", Kind::Type)
}

fn solver_with(ctors: &[&str]) -> Solver {
    let mut s = Solver::new();
    s.declare_datatype(DatatypeDecl::finite_enum(
        "D",
        ctors.iter().map(|c| (*c).to_owned()).collect(),
    ));
    s
}

fn ctor(name: &str) -> Term {
    Term::const_(name, d_ty())
}

fn var(name: &str, ty: Type) -> (Var, Term) {
    let v = Var { name: name.to_owned(), ty };
    let t = Term::Var(Arc::new(v.clone()));
    (v, t)
}

fn ne(a: Term, b: Term) -> Term {
    Term::mk_not(Term::mk_eq(a, b).unwrap()).unwrap()
}

fn is_unsat(r: &SatResult) -> bool {
    matches!(r, SatResult::Unsat { .. })
}

fn is_sat(r: &SatResult) -> bool {
    matches!(r, SatResult::Sat { .. })
}

/// The reported defect: two elements of a two-element sort can differ.
#[test]
fn two_distinct_elements_of_a_two_constructor_enum_exist() {
    let mut s = solver_with(&["A", "B"]);
    let (x, xt) = var("x", d_ty());
    let (y, yt) = var("y", d_ty());
    let goal = Term::mk_exists(x, Term::mk_exists(y, ne(xt, yt)).unwrap()).unwrap();
    s.assert_goal_negation(goal);
    let r = s.check_sat();
    assert!(is_unsat(&r), "∃x∃y:D. x≠y is valid over D = A | B, got {r:?}");
}

/// Three binders deep over a three-constructor enum — the prefix is expanded in
/// one round, so the three-round budget is not the limit.
#[test]
fn three_pairwise_distinct_elements_of_a_three_constructor_enum_exist() {
    let mut s = solver_with(&["A", "B", "C"]);
    let (x, xt) = var("x", d_ty());
    let (y, yt) = var("y", d_ty());
    let (z, zt) = var("z", d_ty());
    let body = Term::mk_and(
        ne(xt.clone(), yt.clone()),
        Term::mk_and(ne(yt, zt.clone()), ne(xt, zt)).unwrap(),
    )
    .unwrap();
    let goal = Term::mk_exists(
        x,
        Term::mk_exists(y, Term::mk_exists(z, body).unwrap()).unwrap(),
    )
    .unwrap();
    s.assert_goal_negation(goal);
    let r = s.check_sat();
    assert!(is_unsat(&r), "three pairwise-distinct D's exist, got {r:?}");
}

/// The satisfiable direction must survive: four pairwise-distinct elements of a
/// three-element sort do NOT exist, so the goal is invalid — never `unsat`.
#[test]
fn four_distinct_elements_of_a_three_constructor_enum_do_not_exist() {
    let mut s = solver_with(&["A", "B", "C"]);
    let names = ["w", "x", "y", "z"];
    let vs: Vec<(Var, Term)> = names.iter().map(|n| var(n, d_ty())).collect();
    let mut body: Option<Term> = None;
    for i in 0..vs.len() {
        for j in (i + 1)..vs.len() {
            let c = ne(vs[i].1.clone(), vs[j].1.clone());
            body = Some(match body {
                None => c,
                Some(b) => Term::mk_and(b, c).unwrap(),
            });
        }
    }
    let mut goal = body.unwrap();
    for (v, _) in vs.into_iter().rev() {
        goal = Term::mk_exists(v, goal).unwrap();
    }
    s.assert_goal_negation(goal);
    let r = s.check_sat();
    assert!(!is_unsat(&r), "pigeonhole: the goal is invalid, must not be unsat");
}

#[test]
fn exists_an_element_equal_to_a_constructor() {
    let mut s = solver_with(&["A", "B", "C"]);
    let (x, xt) = var("x", d_ty());
    s.assert_goal_negation(Term::mk_exists(x, Term::mk_eq(xt, ctor("A")).unwrap()).unwrap());
    assert!(is_unsat(&s.check_sat()));
}

#[test]
fn every_element_equal_to_one_constructor_is_invalid() {
    let mut s = solver_with(&["A", "B", "C"]);
    let (x, xt) = var("x", d_ty());
    s.assert_goal_negation(Term::mk_forall(x, Term::mk_eq(xt, ctor("A")).unwrap()).unwrap());
    let r = s.check_sat();
    assert!(is_sat(&r), "∀x:D. x = A is false over D = A | B | C, got {r:?}");
}

#[test]
fn every_element_is_some_constructor() {
    let mut s = solver_with(&["A", "B", "C"]);
    let (x, xt) = var("x", d_ty());
    let body = Term::mk_or(
        Term::mk_eq(xt.clone(), ctor("A")).unwrap(),
        Term::mk_or(
            Term::mk_eq(xt.clone(), ctor("B")).unwrap(),
            Term::mk_eq(xt, ctor("C")).unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    s.assert_goal_negation(Term::mk_forall(x, body).unwrap());
    let r = s.check_sat();
    assert!(is_unsat(&r), "exhaustiveness is valid, got {r:?}");
}

/// `∀x:D. p(x)` and `¬p(c)` for a ground `c : D`. The instances `p(A)`, `p(B)`
/// alone do not refute it — a ground model can put `c` outside `{A, B}` — so
/// this needs the exhaustiveness lemma `c = A ∨ c = B`.
#[test]
fn a_ground_element_is_covered_by_the_enumeration() {
    let mut s = solver_with(&["A", "B"]);
    let p = Term::const_("p", Type::fun(d_ty(), Type::bool_()).unwrap());
    let c = Term::var("c", d_ty());
    let (x, xt) = var("x", d_ty());
    s.assert(Term::mk_forall(x, Term::app(p.clone(), xt).unwrap()).unwrap());
    s.assert(Term::mk_not(Term::app(p, c).unwrap()).unwrap());
    let r = s.check_sat();
    assert!(is_unsat(&r), "c is A or B, and p holds at both; got {r:?}");
}

/// Mixed finite + Int: `∃x:D. ∀n:Int. g(n) = g(n)` is valid.
#[test]
fn mixed_finite_and_int_quantifiers() {
    let mut s = solver_with(&["A", "B"]);
    let g = Term::const_("g", Type::fun(int_ty(), int_ty()).unwrap());
    let (x, _) = var("x", d_ty());
    let (n, nt) = var("n", int_ty());
    let gn = Term::app(g, nt).unwrap();
    let goal = Term::mk_exists(x, Term::mk_forall(n, Term::mk_eq(gn.clone(), gn).unwrap()).unwrap())
        .unwrap();
    s.assert_goal_negation(goal);
    assert!(is_unsat(&s.check_sat()));
}

/// Mixed and satisfiable: `∀x:D. f(x) = A` is not valid (f is free).
#[test]
fn mixed_uninterpreted_function_into_the_enum_is_not_refuted() {
    let mut s = solver_with(&["A", "B"]);
    let f = Term::const_("f", Type::fun(d_ty(), d_ty()).unwrap());
    let (x, xt) = var("x", d_ty());
    let goal =
        Term::mk_forall(x, Term::mk_eq(Term::app(f, xt).unwrap(), ctor("A")).unwrap()).unwrap();
    s.assert_goal_negation(goal);
    let r = s.check_sat();
    assert!(!is_unsat(&r), "f is unconstrained, the goal is invalid; got {r:?}");
}
