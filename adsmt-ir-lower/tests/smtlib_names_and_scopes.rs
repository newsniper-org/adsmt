//! The SMT-LIB face → lowering → engine pipeline on two defect classes.
//!
//! (d) A `|quoted|` symbol is a NAME: `|5|` used to lose its bars in the
//! tokenizer and become the numeral `5`, and a symbol spelled like a name the
//! toolchain generates (`x!0`, `@sk_x_0`, `C!sel0`, …) used to be that object.
//! (e) `push`/`pop` were no-ops, so a popped assertion stayed asserted.
//!
//! Every expected verdict below is z3's. `unknown` would be acceptable where
//! noted; the wrong answer is never acceptable.

use adsmt_engine::{SatResult, Solver};
use adsmt_ir::{Env, Term};
use adsmt_ir_lower::lower;
use adsmt_ir_smtlib::elaborate;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum V {
    Sat,
    Unsat,
    Unknown,
}

fn decide(env: &Env, goals: &[Term]) -> V {
    let Ok(l) = lower(env, goals) else { return V::Unknown };
    let mut s = Solver::new();
    for d in l.datatypes {
        if !s.declare_datatype(d) {
            return V::Unknown;
        }
    }
    for g in l.goals.into_iter().chain(l.extra_hyps).chain(l.range_axioms) {
        s.assert(g);
    }
    match s.check_sat() {
        SatResult::Sat { .. } if l.bound_skipped.iter().any(|b| *b) => V::Unknown,
        SatResult::Sat { .. } => V::Sat,
        SatResult::Unsat { .. } => V::Unsat,
        _ => V::Unknown,
    }
}

/// One verdict per `(check-sat)` (or one for the final set when there is none).
fn verdicts(src: &str) -> Vec<V> {
    let e = elaborate(src).unwrap_or_else(|err| panic!("{src}\n{err}"));
    if e.checks.is_empty() {
        return vec![decide(&e.env, &e.goals)];
    }
    e.checks.iter().map(|c| decide(&c.env, &c.goals)).collect()
}

/// A script z3 calls `sat`: anything but `unsat`, and record what we got.
fn not_unsat(src: &str) -> V {
    let v = verdicts(src);
    assert_eq!(v.len(), 1);
    assert_ne!(v[0], V::Unsat, "wrong unsat:\n{src}");
    v[0]
}

#[test]
fn a_quoted_numeral_is_a_constant() {
    for (sym, lit) in [("|5|", "5"), ("|0|", "0"), ("|007|", "7"), ("|2.5|", "2.5")] {
        let sort = if lit.contains('.') { "Real" } else { "Int" };
        let src = format!("(declare-const {sym} {sort})\n(assert (not (= {sym} {lit})))\n(check-sat)\n");
        let v = not_unsat(&src);
        // (the Real twin may come back `unknown` — never `unsat`)
        if sort == "Int" {
            assert_eq!(v, V::Sat, "{src}");
        }
    }
    // two quoted numerals are two constants, not two distinct numbers
    let src = "(declare-sort S 0)(declare-const |1| S)(declare-const |2| S)(assert (= |1| |2|))";
    assert_eq!(not_unsat(src), V::Sat);
}

#[test]
fn a_symbol_spelled_like_a_generated_name_is_the_users() {
    for sym in [
        "x!0", "|x!0|", "|!x.0|", "!x.0", "@sk_x_0", "|!sk.x.0|", "%if#0%", "|!if.0|", "__bva_0",
        "|!!x|", "|!|",
    ] {
        // the lowering binds `forall y` as its first fresh binder
        let src = format!(
            "(declare-const {sym} Int)\n(assert (not (forall ((y Int)) (>= y {sym}))))\n(check-sat)\n"
        );
        assert_eq!(not_unsat(&src), V::Sat, "{src}");
    }
}

/// The lowering's canonical selector (`!sel0.C`; it was `C!sel0`): a user UF
/// spelled either way is uninterpreted, not the selector.
#[test]
fn a_function_spelled_like_a_selector_is_uninterpreted() {
    for f in ["C!sel0", "|!sel0.C|"] {
        let src = format!(
            "(declare-datatype D ((C (fld Int))))\n(declare-fun {f} (D) Int)\n\
             (assert (not (= ({f} (C 5)) 5)))\n(check-sat)\n"
        );
        assert_ne!(verdicts(&src)[0], V::Unsat, "{src}");
    }
}

#[test]
fn a_popped_assertion_is_gone() {
    let src = "(declare-const x Int)\n(push 1)\n(assert (= x 1))\n(pop 1)\n(assert (= x 2))\n(check-sat)\n";
    assert_eq!(verdicts(src), [V::Sat]);
}

#[test]
fn each_check_sat_sees_its_own_scope() {
    let src = "(declare-const x Int)\n(push 1)\n(assert (= x 1))\n(check-sat)\n(assert (= x 2))\n\
               (check-sat)\n(pop 1)\n(assert (= x 2))\n(check-sat)\n";
    assert_eq!(verdicts(src), [V::Sat, V::Unsat, V::Sat]);
}

/// Declarations are scoped too: a name declared inside a popped scope can be
/// declared again (at another sort), as SMT-LIB allows.
#[test]
fn a_popped_declaration_can_be_redeclared() {
    let src = "(push 1)\n(declare-const x Int)\n(assert (> x 0))\n(pop 1)\n\
               (declare-const x Bool)\n(assert (not x))\n(check-sat)\n";
    assert_eq!(verdicts(src), [V::Sat]);
}

#[test]
fn reset_forgets_everything() {
    let src = "(declare-const x Int)\n(assert (= x 1))\n(reset)\n(declare-const x Int)\n\
               (assert (= x 2))\n(check-sat)\n";
    assert_eq!(verdicts(src), [V::Sat]);
}
