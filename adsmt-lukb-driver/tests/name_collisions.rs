//! A user identifier spelled like a name the toolchain GENERATES, or like a
//! numeral, must be the user's own symbol.
//!
//! A backtick identifier takes any text. Before the reserved namespace
//! (`adsmt_names`), `` `x!0` `` was the lowering's first binder, `` `@sk_x!0_0` ``
//! the engine's first Skolem constant, `` `C!sel0` `` a datatype selector and
//! `` `5` `` the number five — target terms are identified by name and sort, so
//! each of these flipped a satisfiable query to `unsat`. Every program below
//! has a countermodel (z3: `sat`), so `Unsat` is the wrong answer.

use adsmt_ir_lukb::TriState;
use adsmt_lukb_driver::solve;

/// `src`'s goal fails in some model: `Unsat` would be a wrong answer.
fn refutable(src: &str) -> TriState {
    let v = solve(src).collapse();
    assert_ne!(v, TriState::Unsat, "a proof of a goal that has a countermodel:\n{src}");
    v
}

/// Names the toolchain generates now or generated before the namespace, plus
/// their escaped forms.
const SPELLINGS: &[&str] = &[
    "x!0", "x!1", "!x.0", "!x.1", "!!x.0", "@sk_x!0_0", "@sk_!x.0_0", "!sk.!x.0.0", "!sk.x.0",
    "%if#0%", "!if.0", "__bva_0", "!bva.0", "!mbqi-fresh!Int", "!match.0", "!arg.0", "!solve.0",
    "!self", "!tseitin!x", "!!",
];

/// (a) the lowering's binder `x!0`, and every other generated spelling, at the
/// position of a free constant: `forall y: Int. y >= c` is false for every `c`.
#[test]
fn a_constant_spelled_like_a_lowered_binder_is_not_the_binder() {
    for name in SPELLINGS {
        for sort in ["Int", "Nat"] {
            let src = format!("const `{name}`: {sort}\ngoal: forall y: Int. y >= `{name}`\n");
            assert_eq!(refutable(&src), TriState::Sat, "{src}");
        }
    }
}

/// (b) the engine's Skolem constant: refuting `forall x. x <= c` Skolemizes
/// `exists x. x > c`, and a Skolem named like `c` made that `c > c`.
#[test]
fn a_constant_spelled_like_a_skolem_is_not_the_skolem() {
    for name in SPELLINGS {
        let src = format!("const `{name}`: Int\ngoal: forall x: Int. x <= `{name}`\n");
        assert_eq!(refutable(&src), TriState::Sat, "{src}");
    }
}

/// The numeral twin: `` `5` `` is a constant, not the literal 5.
#[test]
fn a_constant_spelled_like_a_numeral_is_not_the_numeral() {
    for (name, lit) in [("5", "5"), ("-3", "-3"), ("007", "7"), ("0", "0")] {
        let src = format!("const `{name}`: Int\ngoal: `{name}` = {lit}\n");
        assert_eq!(refutable(&src), TriState::Sat, "{src}");
    }
    let src = "sort S\nconst `1`: S\nconst `2`: S\ngoal: not (`1` = `2`)\n";
    assert_ne!(refutable(src), TriState::Unsat);
    let src = "const `2.5`: Real\ngoal: `2.5` = 2.5\n";
    assert_ne!(refutable(src), TriState::Unsat);
}

/// A user function spelled like the OLD canonical selector (`succ!sel0`) or the
/// new one, escaped, is an ordinary uninterpreted function.
#[test]
fn a_function_spelled_like_a_selector_is_not_the_selector() {
    for name in ["succ!sel0", "!sel0.succ"] {
        let src = format!(
            "data P = zero | succ(pred: P)\nfn `{name}`(p: P): P\ngoal: `{name}`(succ(zero)) = zero\n"
        );
        assert_ne!(refutable(&src), TriState::Unsat, "{src}");
    }
}

/// Several goals are several obligations: `x > 0` and `x <= 0` cannot both be
/// valid, so the module is not verified.
#[test]
fn two_goals_are_decided_one_at_a_time() {
    let src = "const x: Int\ngoal: x > 0\ngoal: x <= 0\n";
    assert_eq!(refutable(src), TriState::Sat);
}
