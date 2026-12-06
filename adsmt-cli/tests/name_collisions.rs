//! The native path: a user symbol spelled like a name the engine generates
//! (a Skolem constant, an arithmetic interface atom, a bit-blast atom, …) is
//! the user's own symbol. `@sk_x_0` was the engine's first Skolem constant, so
//! `exists x. x > @sk_x_0` Skolemized to `@sk_x_0 > @sk_x_0` and came back
//! `unsat` (z3: `sat`). Every script here is `sat` per z3; `unknown` would be
//! sound, `unsat` is the bug.

use std::io::Write;
use std::process::{Command, Stdio};

fn verdict(input: &str) -> String {
    let mut child = Command::new(env!("CARGO_BIN_EXE_lu-smt"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env_remove("ADSMT_DELEGATE")
        .spawn()
        .expect("spawn lu-smt");
    child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").trim().to_string()
}

#[test]
fn a_symbol_spelled_like_a_skolem_is_not_the_skolem() {
    for sym in ["@sk_x_0", "@sk_x_1", "|!sk.x.0|", "!sk.x.0", "|!sk.x.1|"] {
        let src = format!(
            "(declare-const {sym} Int)\n(assert (exists ((x Int)) (> x {sym})))\n(check-sat)\n"
        );
        assert_ne!(verdict(&src), "unsat", "{src}");
    }
}

#[test]
fn a_symbol_spelled_like_an_interface_atom_is_the_users() {
    for sym in ["%if#0%", "|!if.0|", "__bva_0", "|!bva.0|", "|!x.0|", "x!0"] {
        let src = format!(
            "(declare-fun f (Int) Int)\n(declare-const {sym} Int)\n\
             (assert (= {sym} 5))\n(assert (> (f 1) 7))\n(check-sat)\n"
        );
        assert_ne!(verdict(&src), "unsat", "{src}");
    }
}

#[test]
fn a_quoted_numeral_is_a_symbol() {
    let src = "(declare-const |5| Int)\n(assert (not (= |5| 5)))\n(check-sat)\n";
    assert_ne!(verdict(src), "unsat");
}

#[test]
fn a_model_prints_the_users_spelling() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_lu-smt"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"(declare-const !p Bool)\n(assert !p)\n(check-sat)\n(get-model)\n")
        .unwrap();
    let out = String::from_utf8(child.wait_with_output().unwrap().stdout).unwrap();
    assert!(out.contains("(define-fun !p () Bool true)"), "{out}");
    assert!(!out.contains("!!"), "{out}");
}
