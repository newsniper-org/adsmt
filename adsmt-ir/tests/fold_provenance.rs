//! `whnf`'s ground integer folds (`Int.lt 2 1 ↦ false`, `Int.add 1 2 ↦ 3`,
//! `= Int 1 2 ↦ false`, …) give δ-content to the arithmetic theory's operators.
//! They may fire only on the operators the theory installer admitted
//! ([`Env::is_theory_symbol`]) — never on a same-spelled constant someone else
//! declared, which is an opaque symbol the kernel has no claim over.

use adsmt_ir::{Env, Term, is_def_eq, postulate, theory, whnf};

/// An environment that spells the SMT-LIB arithmetic names but never ran a
/// theory installer: every name is a plain postulate.
fn look_alike() -> Env {
    let mut env = Env::new();
    postulate(&mut env, theory::INT, Term::type_(0)).unwrap();
    let int = Term::cnst(theory::INT);
    let prop = Term::prop();
    let rel = Term::arrow(int.clone(), Term::arrow(int.clone(), prop.clone()));
    let op = Term::arrow(int.clone(), Term::arrow(int.clone(), int.clone()));
    for r in [theory::INT_LT, theory::INT_LE, theory::INT_GT, theory::INT_GE] {
        postulate(&mut env, r, rel.clone()).unwrap();
    }
    for o in [theory::INT_ADD, theory::INT_SUB] {
        postulate(&mut env, o, op.clone()).unwrap();
    }
    postulate(&mut env, theory::INT_NEG, Term::arrow(int.clone(), int.clone())).unwrap();
    for k in ["1", "2", "3", "-1"] {
        postulate(&mut env, k, int.clone()).unwrap();
    }
    postulate(&mut env, "true", prop.clone()).unwrap();
    postulate(&mut env, "false", prop.clone()).unwrap();
    let eq_ty = Term::pi(
        Term::type_(0),
        Term::arrow(Term::bound(0), Term::arrow(Term::bound(0), prop)),
    );
    postulate(&mut env, "=", eq_ty).unwrap();
    env
}

fn bin(op: &str, a: &str, b: &str) -> Term {
    Term::apps(Term::cnst(op), [Term::cnst(a), Term::cnst(b)])
}

#[test]
fn a_look_alike_operator_is_not_folded() {
    let env = look_alike();
    for name in [theory::INT, theory::INT_LT, theory::INT_ADD] {
        assert!(!env.is_theory_symbol(name), "`{name}` is a plain postulate here");
    }
    let cases = [
        (bin(theory::INT_LT, "2", "1"), "false"),
        (bin(theory::INT_LE, "1", "2"), "true"),
        (bin(theory::INT_GT, "2", "1"), "true"),
        (bin(theory::INT_GE, "1", "2"), "false"),
        (bin(theory::INT_ADD, "1", "2"), "3"),
        (bin(theory::INT_SUB, "2", "1"), "1"),
        (Term::app(Term::cnst(theory::INT_NEG), Term::cnst("1")), "-1"),
        (
            Term::apps(Term::cnst("="), [Term::cnst(theory::INT), Term::cnst("1"), Term::cnst("2")]),
            "false",
        ),
    ];
    for (t, spelled_value) in cases {
        let w = whnf(&env, &t);
        assert_eq!(w, t, "a look-alike application must stay stuck, got {w:?} for {t:?}");
        assert!(
            !is_def_eq(&env, &t, &Term::cnst(spelled_value)),
            "{t:?} must not be convertible with `{spelled_value}`"
        );
    }
}

#[test]
fn the_theory_operators_still_fold() {
    let mut env = Env::new();
    theory::install_int_real(&mut env).unwrap();
    let int = Term::cnst(theory::INT);
    for k in ["1", "2", "3"] {
        postulate(&mut env, k, int.clone()).unwrap();
    }
    let prop = Term::prop();
    postulate(&mut env, "true", prop.clone()).unwrap();
    postulate(&mut env, "false", prop.clone()).unwrap();
    let eq_ty = Term::pi(
        Term::type_(0),
        Term::arrow(Term::bound(0), Term::arrow(Term::bound(0), prop)),
    );
    postulate(&mut env, "=", eq_ty).unwrap();
    assert_eq!(whnf(&env, &bin(theory::INT_ADD, "1", "2")), Term::cnst("3"));
    assert_eq!(whnf(&env, &bin(theory::INT_LT, "2", "1")), Term::cnst("false"));
    let eq = Term::apps(Term::cnst("="), [int, Term::cnst("1"), Term::cnst("2")]);
    assert_eq!(whnf(&env, &eq), Term::cnst("false"));
}
