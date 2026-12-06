//! The **arithmetic theory prelude** — the kernel-side `Int`/`Real`/`Nat`/`WNat`
//! sorts, their arithmetic/comparison operators (including the closed
//! `Nat`/`WNat` addition and multiplication), the inter-sort injections, and
//! the number-theory built-ins (`pow`/`mod`/`odd`/`prime`), installed into an
//! [`Env`] as **`open` theory postulates** — except `nat2real`/`wnat2real`,
//! which are kernel definitions through `int2real` (see [`install_arith`]).
//!
//! ## Provenance
//!
//! Every postulate here is admitted through the kernel's theory admitter, which
//! marks it ([`Env::is_theory_symbol`]) and journals it as
//! [`AdmissionStep::TheoryPostulate`](crate::AdmissionStep::TheoryPostulate).
//! A consumer that gives these symbols meaning must check that mark, not the
//! spelling: the SMT-LIB face installs only [`install_int_real`], so `Nat`,
//! `nat2int`, `Nat.add`, … are free names there, and a script may declare them
//! at exactly the types below. The CIC→HOL lowering checks it, and so do the
//! kernel's own ground folds in [`whnf`](crate::whnf).
//!
//! ## Trust boundary
//!
//! Everything here is [`Modality::Open`](crate::Modality::Open) — *opaque to the
//! kernel* — except the two definitional Real injections, whose bodies only
//! compose other prelude symbols. The kernel **type-checks** arithmetic terms
//! (so `Int.add` applied to two `Int`s is an `Int`, `Int.lt` is a `Prop`, …);
//! deciding arithmetic is the **solver's** job, downstream of the CIC→HOL
//! lowering. There is no new `TermKind` and no new typing rule; literals are
//! face-postulated opaque constants. The one exception is conversion: `whnf`
//! folds a GROUND integer comparison, sum, difference or negation of two
//! numeral constants (`Int.lt 1 2 ↦ true`, `Int.add 1 2 ↦ 3`, and `=` at
//! `Int`), and only for the operators carrying the theory mark — a
//! same-spelled constant from anywhere else stays stuck.
//!
//! ## The strict `Nat` / `WNat` distinction
//!
//! `Nat = {1, 2, 3, …}` (0 **excluded**) and `WNat = {0, 1, 2, …}` (0
//! **included**) are **distinct sorts** — NOT kernel subtypes (the kernel has no
//! subtyping). The `⊂` chain `Nat ⊂ WNat ⊂ Int ⊂ Real` is realised by the
//! **explicit total injections** [`NAT2WNAT`], [`WNAT2INT`], [`INT2REAL`] (and
//! the convenience composites [`NAT2INT`] (postulated), [`WNAT2REAL`] and
//! [`NAT2REAL`] (defined through `int2real`)) that a face inserts where a
//! value of a wider sort is expected — there is no silent coercion. This is exactly the precision a postulate library needs (choosing
//! `Nat` vs `WNat` is the soundness boundary for e.g. Fermat's Last Theorem).
//!
//! ## What `Nat` and `WNat` are closed under
//!
//! Both are closed under **addition and multiplication**, so each carries its
//! own [`NAT_ADD`]/[`NAT_MUL`] and [`WNAT_ADD`]/[`WNAT_MUL`] (`S → S → S`): the
//! sum or product of two `Nat`s is a `Nat` without leaving the sort. Neither is
//! closed under subtraction or negation (`1 - 2`, `-1`), so those exist only
//! at `Int`/`Real` and a face reaches them through the injections. There is no
//! injection downward. Like every operator here these four are opaque to the
//! kernel; the CIC→HOL lowering gives them the meaning of `Int.add`/`Int.mul`
//! on the injected operands, and asserts the carrier's lower bound for a
//! closed sum or product.
//!
//! ## Literals
//!
//! A numeral is an opaque constant admitted at `Int` or `Real` only, so no
//! literal, `0` included, is a `Nat` or a `WNat` today. The owner has decided
//! (2026-11-12) that a positive integer literal will be a `Nat` and `0` a
//! `WNat`, with the suffixes `wnat`, `int`, `posit`, `nonneg` and `real` for
//! another reading. That is decided, not implemented.
//!
//! See `~/AD1/docs/design/LUKB_SUCCESSOR_SURFACE.md` (§7, §9) for the surface
//! design this backs.

use crate::{Env, Term, TypeError};

// ── sort names ──────────────────────────────────────────────────────────
pub const INT: &str = "Int";
pub const REAL: &str = "Real";
pub const NAT: &str = "Nat";
pub const WNAT: &str = "WNat";

// ── injection names (no silent coercion; a face inserts these) ───────────
pub const NAT2WNAT: &str = "nat2wnat";
pub const WNAT2INT: &str = "wnat2int";
pub const INT2REAL: &str = "int2real";
/// Composite convenience injections (so a face need not build the
/// composition term): `nat2int` is postulated; `nat2real`/`wnat2real` are
/// defined as that composition (see [`install_arith`]).
pub const NAT2INT: &str = "nat2int";
pub const WNAT2REAL: &str = "wnat2real";
pub const NAT2REAL: &str = "nat2real";

// ── Int operators ───────────────────────────────────────────────────────
pub const INT_ADD: &str = "Int.add";
pub const INT_SUB: &str = "Int.sub";
pub const INT_MUL: &str = "Int.mul";
pub const INT_NEG: &str = "Int.neg";
pub const INT_DIV: &str = "Int.div"; // Euclidean (SMT-LIB `div`)
pub const INT_MOD: &str = "Int.mod"; // Euclidean (SMT-LIB `mod`)
pub const INT_ABS: &str = "Int.abs";
pub const INT_LT: &str = "Int.lt";
pub const INT_LE: &str = "Int.le";
pub const INT_GT: &str = "Int.gt";
pub const INT_GE: &str = "Int.ge";

// ── closed Nat / WNat operators (addition and multiplication only) ──────
pub const NAT_ADD: &str = "Nat.add";
pub const NAT_MUL: &str = "Nat.mul";
pub const WNAT_ADD: &str = "WNat.add";
pub const WNAT_MUL: &str = "WNat.mul";

// ── Real operators ──────────────────────────────────────────────────────
pub const REAL_ADD: &str = "Real.add";
pub const REAL_SUB: &str = "Real.sub";
pub const REAL_MUL: &str = "Real.mul";
pub const REAL_NEG: &str = "Real.neg";
pub const REAL_DIV: &str = "Real.div"; // real division `/`
pub const REAL_LT: &str = "Real.lt";
pub const REAL_LE: &str = "Real.le";
pub const REAL_GT: &str = "Real.gt";
pub const REAL_GE: &str = "Real.ge";

// ── number-theory built-ins (lu-kb-successor surface; perf primitives) ──
pub const POW: &str = "pow"; // pow : Int → Int → Int  (base^exp; domain meaning = solver's)
pub const ODD: &str = "odd"; // odd : Int → Prop
pub const PRIME: &str = "prime"; // prime : Int → Prop

// helper type constructors used across both installers.
fn binop(t: Term) -> Term {
    Term::arrow(t.clone(), Term::arrow(t.clone(), t))
}
fn rel(t: Term) -> Term {
    Term::arrow(t.clone(), Term::arrow(t, Term::prop()))
}
fn un(t: Term) -> Term {
    Term::arrow(t.clone(), t)
}

/// The **theory signature table**: the type of every constant a theory
/// installer admits as a theory symbol, or `None` for any other name.
///
/// This is the single source of truth for both installers and for the kernel's
/// theory admitter, which refuses a (name, type) pair not listed here — so a
/// constant carrying the theory mark ([`Env::is_theory_symbol`]) always has
/// exactly its theory type. `nat2real`/`wnat2real` are not listed: they are
/// DEFINITIONS ([`install_arith`]), not postulates, and need no interpretation
/// of their own.
pub fn signature(name: &str) -> Option<Term> {
    let int = || Term::cnst(INT);
    let real = || Term::cnst(REAL);
    let nat = || Term::cnst(NAT);
    let wnat = || Term::cnst(WNAT);
    Some(match name {
        INT | REAL | NAT | WNAT => Term::type_(0),
        INT2REAL => Term::arrow(int(), real()),
        INT_ADD | INT_SUB | INT_MUL | INT_DIV | INT_MOD | POW => binop(int()),
        INT_NEG | INT_ABS => un(int()),
        INT_LT | INT_LE | INT_GT | INT_GE => rel(int()),
        REAL_ADD | REAL_SUB | REAL_MUL | REAL_DIV => binop(real()),
        REAL_NEG => un(real()),
        REAL_LT | REAL_LE | REAL_GT | REAL_GE => rel(real()),
        NAT2WNAT => Term::arrow(nat(), wnat()),
        WNAT2INT => Term::arrow(wnat(), int()),
        NAT2INT => Term::arrow(nat(), int()),
        NAT_ADD | NAT_MUL => binop(nat()),
        WNAT_ADD | WNAT_MUL => binop(wnat()),
        ODD | PRIME => Term::arrow(int(), Term::prop()),
        _ => return None,
    })
}

/// Admit each of `names` as a theory symbol at its [`signature`] type.
fn admit(env: &mut Env, names: &[&str]) -> Result<(), TypeError> {
    for &name in names {
        let ty = signature(name).expect("every installed name is in the signature table");
        crate::check::postulate_theory(env, name, ty)?;
    }
    Ok(())
}

/// The SMT-LIB-standard core, in admission order.
const INT_REAL_CORE: &[&str] = &[
    INT, REAL, INT2REAL, INT_ADD, INT_SUB, INT_MUL, INT_DIV, INT_MOD, INT_NEG, INT_ABS, INT_LT,
    INT_LE, INT_GT, INT_GE, REAL_ADD, REAL_SUB, REAL_MUL, REAL_DIV, REAL_NEG, REAL_LT, REAL_LE,
    REAL_GT, REAL_GE,
];

/// Install **only the SMT-LIB-standard arithmetic** — the `Int` and `Real`
/// sorts, their operators, and the `int2real` injection. This is what the
/// SMT-LIB face installs: it must NOT reserve `Nat`/`WNat`/`pow`/`odd`/`prime`
/// or the `Nat.*`/`WNat.*` operators, which are **not** SMT-LIB sorts/symbols
/// (a user may legitimately `(declare-datatype Nat …)`). All postulates are
/// `open` and carry the theory mark ([`Env::is_theory_symbol`]). Errors with
/// [`TypeError::DuplicateConst`] if a name is already taken.
pub fn install_int_real(env: &mut Env) -> Result<(), TypeError> {
    admit(env, INT_REAL_CORE)
}

/// Install the **full lu-kb-successor arithmetic prelude**: the SMT-LIB core
/// ([`install_int_real`]) PLUS the strict `Nat`/`WNat` sorts, their closed
/// addition and multiplication, the inter-sort injections, and the
/// number-theory built-ins `pow`/`odd`/`prime`. This is what the lu-kb face
/// installs (the surface uses `Nat`/`WNat`/`pow`/… as reserved built-ins).
///
/// Every constant is an `open` theory symbol EXCEPT the two Real injections
/// out of the refinement carriers, which are kernel **definitions**
/// (`Modality::Def`, δ-unfolding):
///
/// ```text
/// nat2real  := λx:Nat.  int2real (nat2int x)
/// wnat2real := λx:WNat. int2real (wnat2int x)
/// ```
///
/// So `nat2real n` is definitionally `int2real (nat2int n)` and a consumer
/// interprets it through the symbols it already interprets; it needs no
/// meaning of its own. (There is no surface `def`; this is a kernel definition
/// only.)
pub fn install_arith(env: &mut Env) -> Result<(), TypeError> {
    install_int_real(env)?;
    admit(env, &[NAT, WNAT, NAT2WNAT, WNAT2INT, NAT2INT])?;
    for (name, carrier, inj) in [(NAT2REAL, NAT, NAT2INT), (WNAT2REAL, WNAT, WNAT2INT)] {
        let ty = Term::arrow(Term::cnst(carrier), Term::cnst(REAL));
        let body = Term::lam(
            Term::cnst(carrier),
            Term::app(Term::cnst(INT2REAL), Term::app(Term::cnst(inj), Term::bound(0))),
        );
        crate::check::define(env, name, ty, body)?;
    }
    admit(env, &[NAT_ADD, NAT_MUL, WNAT_ADD, WNAT_MUL, POW, ODD, PRIME])
}

/// Whether `env` already has the arithmetic core installed (checks the `Int`
/// sort). Lets a face install it at most once across several inputs.
pub fn arith_installed(env: &Env) -> bool {
    env.lookup(INT).is_some()
}

/// Idempotently mint an **integer numeral** as an opaque `open` constant of
/// sort `Int`, returning the term `Const(canonical)`. `canonical` must already be
/// the canonical decimal spelling (e.g. `"42"`); the face is responsible for
/// canonicalising `#x2A` / leading-zero / sign forms before calling.
///
/// The constant carries the literal mark ([`Env::is_literal`]): a consumer
/// reads the number off the name only when the mark is there. A user
/// identifier cannot reach this spelling — every face escapes a numeral-shaped
/// user name (`adsmt_names::escape`), and a numeral-spelled name that is
/// already declared WITHOUT the mark is refused rather than reused.
pub fn int_literal(env: &mut Env, canonical: &str) -> Result<Term, TypeError> {
    literal(env, canonical, INT)
}

/// Idempotently mint a **real/decimal numeral** as an opaque `open` constant
/// of sort `Real` (e.g. canonical `"3.14"`). See [`int_literal`].
pub fn real_literal(env: &mut Env, canonical: &str) -> Result<Term, TypeError> {
    literal(env, canonical, REAL)
}

fn literal(env: &mut Env, canonical: &str, sort: &str) -> Result<Term, TypeError> {
    if env.lookup(canonical).is_some() {
        // Re-use an already-minted literal — but only a literal: a constant of
        // the same spelling that some other path declared is not this number.
        if env.is_literal(canonical) {
            return Ok(Term::cnst(canonical));
        }
        return Err(TypeError::DuplicateConst(format!(
            "{canonical} (declared, but not as the numeral)"
        )));
    }
    crate::check::postulate_literal(env, canonical, Term::cnst(sort))?;
    Ok(Term::cnst(canonical))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Ctx, Modality, Term, infer, is_def_eq, postulate};

    fn env_with_arith() -> Env {
        let mut env = Env::new();
        install_arith(&mut env).expect("prelude installs cleanly");
        env
    }

    #[test]
    fn prelude_installs_and_is_detected() {
        let env = env_with_arith();
        assert!(arith_installed(&env));
        for s in [
            INT, REAL, NAT, WNAT, INT_ADD, REAL_DIV, POW, ODD, PRIME, NAT2INT, NAT_ADD, NAT_MUL,
            WNAT_ADD, WNAT_MUL,
        ] {
            assert!(env.lookup(s).is_some(), "missing postulate `{s}`");
        }
    }

    #[test]
    fn closed_nat_and_wnat_operators_stay_in_their_sort() {
        // `Nat.add n n : Nat`, `WNat.mul w w : WNat`, … — closure is the type.
        let mut env = env_with_arith();
        postulate(&mut env, "n", Term::cnst(NAT)).unwrap();
        postulate(&mut env, "w", Term::cnst(WNAT)).unwrap();
        for (op, arg, sort) in
            [(NAT_ADD, "n", NAT), (NAT_MUL, "n", NAT), (WNAT_ADD, "w", WNAT), (WNAT_MUL, "w", WNAT)]
        {
            let decl = env.lookup(op).expect("installed");
            assert!(matches!(decl.modality, Modality::Open), "`{op}` must be an open postulate");
            let s = Term::cnst(sort);
            assert_eq!(decl.ty, binop(s.clone()), "`{op}` : S → S → S");
            let t = Term::apps(Term::cnst(op), [Term::cnst(arg), Term::cnst(arg)]);
            let ty = infer(&env, &Ctx::new(), &t).unwrap();
            assert!(is_def_eq(&env, &ty, &s), "`{op}` applied: got {ty}");
        }
    }

    #[test]
    fn closed_operators_take_no_operand_of_another_sort() {
        // No silent coercion in either direction: a face must insert the
        // injection (upward) and has nothing to insert downward.
        let mut env = env_with_arith();
        postulate(&mut env, "n", Term::cnst(NAT)).unwrap();
        postulate(&mut env, "w", Term::cnst(WNAT)).unwrap();
        let one = int_literal(&mut env, "1").unwrap();
        let (n, w) = (Term::cnst("n"), Term::cnst("w"));
        // (operator, operands, what is wrong with them)
        for (op, a, b, why) in [
            (NAT_ADD, &w, &n, "WNat where Nat is expected"),
            (NAT_MUL, &n, &one, "Int where Nat is expected"),
            (WNAT_ADD, &n, &w, "Nat where WNat is expected"),
            (WNAT_MUL, &w, &one, "Int where WNat is expected"),
            (INT_ADD, &n, &n, "Nat where Int is expected"),
        ] {
            let bad = Term::apps(Term::cnst(op), [a.clone(), b.clone()]);
            assert!(infer(&env, &Ctx::new(), &bad).is_err(), "`{bad}` must be rejected: {why}");
        }
    }

    #[test]
    fn smtlib_core_does_not_reserve_the_closed_operators() {
        // `install_int_real` is the SMT-LIB face's prelude; `Nat.add` is an
        // ordinary user symbol there.
        let mut env = Env::new();
        install_int_real(&mut env).unwrap();
        for s in [NAT, WNAT, NAT_ADD, NAT_MUL, WNAT_ADD, WNAT_MUL] {
            assert!(env.lookup(s).is_none(), "`{s}` must stay free for SMT-LIB users");
        }
    }

    #[test]
    fn arith_term_type_checks_to_prop() {
        // `Int.lt (Int.add 2 2) 5` : Prop
        let mut env = env_with_arith();
        let two = int_literal(&mut env, "2").unwrap();
        let five = int_literal(&mut env, "5").unwrap();
        let sum = Term::apps(Term::cnst(INT_ADD), [two.clone(), two.clone()]);
        // the sum is an Int
        let sum_ty = infer(&env, &Ctx::new(), &sum).unwrap();
        assert!(is_def_eq(&env, &sum_ty, &Term::cnst(INT)));
        // the comparison is a Prop
        let lt = Term::apps(Term::cnst(INT_LT), [sum, five]);
        let lt_ty = infer(&env, &Ctx::new(), &lt).unwrap();
        assert!(is_def_eq(&env, &lt_ty, &Term::prop()), "got {lt_ty}");
    }

    #[test]
    fn injection_lifts_nat_into_int_arith() {
        // a Nat-sorted variable used in Int arithmetic via the explicit injection.
        let mut env = env_with_arith();
        postulate(&mut env, "n", Term::cnst(NAT)).unwrap();
        let n_as_int = Term::app(Term::cnst(NAT2INT), Term::cnst("n"));
        let one = int_literal(&mut env, "1").unwrap();
        let sum = Term::apps(Term::cnst(INT_ADD), [n_as_int, one]);
        let ty = infer(&env, &Ctx::new(), &sum).unwrap();
        assert!(is_def_eq(&env, &ty, &Term::cnst(INT)), "got {ty}");
    }

    #[test]
    fn pow_and_predicates_type_check() {
        // `prime (pow 2 n)` with n : Nat injected — a number-theory shape.
        let mut env = env_with_arith();
        postulate(&mut env, "n", Term::cnst(NAT)).unwrap();
        let two = int_literal(&mut env, "2").unwrap();
        let n_int = Term::app(Term::cnst(NAT2INT), Term::cnst("n"));
        let p = Term::apps(Term::cnst(POW), [two, n_int]);
        let prime_p = Term::app(Term::cnst(PRIME), p);
        let ty = infer(&env, &Ctx::new(), &prime_p).unwrap();
        assert!(is_def_eq(&env, &ty, &Term::prop()), "got {ty}");
    }

    #[test]
    fn literals_are_idempotent() {
        let mut env = env_with_arith();
        let a = int_literal(&mut env, "42").unwrap();
        let b = int_literal(&mut env, "42").unwrap(); // no DuplicateConst
        assert_eq!(a, b);
        // a decimal of the same digits is a DISTINCT Real literal.
        let r = real_literal(&mut env, "42.0").unwrap();
        assert_ne!(a, r);
        assert!(is_def_eq(&env, &infer(&env, &Ctx::new(), &r).unwrap(), &Term::cnst(REAL)));
    }

    #[test]
    fn mistyped_arith_is_rejected_by_the_kernel() {
        // `Int.add 3.0 2` — a Real argument to an Int operator must FAIL to
        // type-check (the kernel guards the face; soundness of the firewall).
        let mut env = env_with_arith();
        let real = real_literal(&mut env, "3.0").unwrap();
        let two = int_literal(&mut env, "2").unwrap();
        let bad = Term::apps(Term::cnst(INT_ADD), [real, two]);
        assert!(infer(&env, &Ctx::new(), &bad).is_err(), "Real arg to Int.add must be rejected");
    }
}
