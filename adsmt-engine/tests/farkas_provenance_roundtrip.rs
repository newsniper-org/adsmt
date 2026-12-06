// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 윤병익 (BYUNG-IK YEUN) and Y4 contributors

//! A Farkas witness is `TheoryVerified` only when every bound it uses follows
//! from a literal its step assumes — checked through the REAL producer, since
//! hand-built witnesses in `adsmt-cert` can pass while the engine's are wrong.
//!
//! Each case below is solved by the engine; its certificate must re-check
//! with every `LinArith` step verified (none taken on faith), and must stop
//! re-checking once a bound is made stronger than its source. A certificate
//! whose provenance is stripped must still re-check, as unverified: the
//! bounds still re-sum, but nothing ties them to the premises.
//!
//! The cases cover each place the arithmetic theory builds a Farkas witness:
//! two bounds on one variable, the integer tightening of a strict bound, a
//! bound DERIVED by two-var propagation, a Fourier–Motzkin cycle, a clash on
//! one two-var pair, a ground comparison, a negated atom, a scaled bound, and
//! the same over `Real`.

use adsmt_cert::witness::{BoundOp, TheoryWitness};
use adsmt_cert::{Certificate, StepBody};
use adsmt_core::{Kind, Term, Type};
use adsmt_engine::{SatResult, Solver};

fn int_ty() -> Type {
    Type::const_("Int", Kind::Type)
}

fn real_ty() -> Type {
    Type::const_("Real", Kind::Type)
}

/// A numeral as the front end spells it: `int:k` over `Int`, bare `k` over
/// `Real` (the bound store reads both).
fn lit(k: i128, ty: &Type) -> Term {
    if ty.to_string() == "Int" {
        Term::const_(&format!("int:{k}"), ty.clone())
    } else {
        Term::const_(&format!("{k}"), ty.clone())
    }
}

fn bin(op: &str, a: Term, b: Term, out: Type) -> Term {
    let ty = a.type_of();
    let f = Term::const_(op, Type::fun(ty.clone(), Type::fun(ty, out).unwrap()).unwrap());
    Term::app(Term::app(f, a).unwrap(), b).unwrap()
}

fn cmp(op: &str, a: Term, b: Term) -> Term {
    bin(op, a, b, Type::bool_())
}

fn arith(op: &str, a: Term, b: Term) -> Term {
    let ty = a.type_of();
    bin(op, a, b, ty)
}

fn to_real(t: Term) -> Term {
    let f = Term::const_("to_real", Type::fun(int_ty(), real_ty()).unwrap());
    Term::app(f, t).unwrap()
}

fn not(t: Term) -> Term {
    Term::mk_not(t).unwrap()
}

/// Solve `asserts`, which must be unsat, and return its certificate.
fn refute(asserts: Vec<Term>) -> Certificate {
    let mut s = Solver::new();
    for a in &asserts {
        s.assert(a.clone());
    }
    match s.check_sat() {
        SatResult::Unsat { certificate, .. } => certificate.expect("unsat carries a certificate"),
        other => panic!("expected unsat, got {other:?}"),
    }
}

fn linarith_steps(cert: &Certificate) -> Vec<usize> {
    cert.steps
        .iter()
        .enumerate()
        .filter(|(_, s)| {
            matches!(&s.body, StepBody::Theory { witness: TheoryWitness::LinArith(_), .. })
        })
        .map(|(i, _)| i)
        .collect()
}

fn cases() -> Vec<(&'static str, Vec<Term>)> {
    let i = int_ty();
    let r = real_ty();
    let x = Term::var("x", i.clone());
    let y = Term::var("y", i.clone());
    let z = Term::var("z", i.clone());
    let n = Term::var("n", i.clone());
    let xr = Term::var("xr", r.clone());
    vec![
        ("two bounds", vec![cmp(">", x.clone(), lit(5, &i)), cmp("<", x.clone(), lit(0, &i))]),
        (
            "integer tightening",
            vec![cmp(">", x.clone(), lit(0, &i)), cmp("<", x.clone(), lit(1, &i))],
        ),
        (
            "propagated bound",
            vec![
                // `x = y + 1` is the two-var entry `x − y = 1`; with
                // `y ≤ 2` propagation DERIVES `x ≤ 3`, which no literal says.
                Term::mk_eq(x.clone(), arith("+", y.clone(), lit(1, &i))).unwrap(),
                cmp("<=", y.clone(), lit(2, &i)),
                cmp(">=", x.clone(), lit(4, &i)),
            ],
        ),
        (
            "Fourier-Motzkin cycle",
            vec![
                cmp("<=", x.clone(), y.clone()),
                cmp("<=", y.clone(), z.clone()),
                cmp("<", z.clone(), x.clone()),
            ],
        ),
        (
            "same two-var pair",
            vec![Term::mk_eq(x.clone(), y.clone()).unwrap(), cmp(">", x.clone(), y.clone())],
        ),
        (
            "ground comparison",
            vec![not(cmp(">", arith("+", n.clone(), lit(1, &i)), n))],
        ),
        (
            "negated atom",
            vec![not(cmp("<=", x.clone(), lit(2, &i))), cmp("<=", x.clone(), lit(1, &i))],
        ),
        (
            "scaled bound",
            vec![
                cmp("<", arith("*", lit(2, &i), x.clone()), lit(3, &i)),
                cmp(">=", x.clone(), lit(2, &i)),
            ],
        ),
        ("real bounds", vec![cmp("<=", xr.clone(), lit(0, &r)), cmp(">", xr, lit(0, &r))]),
        // The `Int → Real` transport: `to_real(n) ≤ 2.5` is `n ≤ 2` by
        // rounding, which the checker re-derives from the decimal.
        (
            "to_real comparison",
            vec![
                cmp("<=", to_real(x.clone()), Term::const_("2.5", r.clone())),
                cmp(">=", x.clone(), lit(3, &i)),
            ],
        ),
        (
            "to_real equality",
            vec![
                Term::mk_eq(to_real(x.clone()), Term::const_("2.0", r.clone())).unwrap(),
                cmp("<=", x.clone(), lit(1, &i)),
            ],
        ),
    ]
}

#[test]
fn every_engine_farkas_witness_is_verified_from_its_premises() {
    for (name, asserts) in cases() {
        let cert = refute(asserts);
        let lin = linarith_steps(&cert);
        assert!(!lin.is_empty(), "{name}: expected a Farkas step");
        let rep = cert.recheck().unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(rep.unverified_witnesses(), 0, "{name}: {rep:?}");
        assert_eq!(rep.verified_witnesses(), lin.len(), "{name}: {rep:?}");
    }
}

#[test]
fn an_engine_witness_with_a_bound_stronger_than_its_source_is_rejected() {
    // The ground case is left out: its source is the false `1 ≤ 0`, which
    // implies every bound, so strengthening one proves nothing.
    for (name, asserts) in cases().into_iter().filter(|(n, _)| *n != "ground comparison") {
        let mut cert = refute(asserts);
        let i = linarith_steps(&cert)[0];
        let StepBody::Theory { witness: TheoryWitness::LinArith(w), .. } = &mut cert.steps[i].body
        else {
            unreachable!()
        };
        let b = w
            .bounds
            .iter_mut()
            .zip(&w.farkas)
            .find(|(b, m)| **m != 0 && !b.coeffs.is_empty())
            .map(|(b, _)| b)
            .unwrap_or_else(|| panic!("{name}: no bound over a variable"));
        match b.op {
            BoundOp::Le | BoundOp::Lt => b.rhs -= 1,
            BoundOp::Ge | BoundOp::Gt => b.rhs += 1,
            BoundOp::Eq | BoundOp::Ne => panic!("{name}: unexpected {:?}", b.op),
        }
        let err = cert.recheck().expect_err(name);
        assert!(err.to_string().contains("does not follow"), "{name}: {err}");
    }
}

#[test]
fn an_engine_witness_stripped_of_provenance_is_summed_but_not_verified() {
    for (name, asserts) in cases() {
        let mut cert = refute(asserts);
        let lin = linarith_steps(&cert);
        for &i in &lin {
            let StepBody::Theory { witness: TheoryWitness::LinArith(w), .. } =
                &mut cert.steps[i].body
            else {
                unreachable!()
            };
            w.vars.clear();
            w.sources.clear();
        }
        let rep = cert.recheck().unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(rep.verified_witnesses(), 0, "{name}: {rep:?}");
        assert_eq!(rep.unverified_witnesses(), lin.len(), "{name}: {rep:?}");
    }
}
