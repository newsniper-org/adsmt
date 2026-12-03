//! The theory mark ([`Env::is_theory_symbol`]) — set only by the theory
//! installers, carried through clones and the bank journal, re-validated on
//! replay, and lost by any later raw redeclaration.

use adsmt_ir::{
    AdmissionStep, BankError, Decl, Env, Modality, Term, bank_decode, bank_encode, define, is_def_eq,
    postulate, theory, whnf,
};

const ARITH_ONLY: [&str; 11] = [
    theory::NAT,
    theory::WNAT,
    theory::NAT2INT,
    theory::WNAT2INT,
    theory::NAT2WNAT,
    theory::NAT_ADD,
    theory::NAT_MUL,
    theory::WNAT_ADD,
    theory::WNAT_MUL,
    theory::POW,
    theory::PRIME,
];

fn arith() -> Env {
    let mut env = Env::new();
    theory::install_arith(&mut env).unwrap();
    env
}

#[test]
fn the_installers_mark_every_theory_postulate() {
    let env = arith();
    for name in ARITH_ONLY.iter().chain(&[theory::INT, theory::REAL, theory::INT2REAL, theory::INT_ADD]) {
        assert!(env.is_theory_symbol(name), "`{name}` admitted by install_arith must be marked");
        let d = env.lookup(name).unwrap();
        assert!(d.is_open());
        assert_eq!(Some(d.ty.clone()), theory::signature(name), "`{name}` at its signature type");
    }
    // The SMT-LIB core marks only its own names.
    let mut core = Env::new();
    theory::install_int_real(&mut core).unwrap();
    assert!(core.is_theory_symbol(theory::INT2REAL) && core.is_theory_symbol(theory::REAL_GE));
    for name in ARITH_ONLY {
        assert!(!core.is_theory_symbol(name), "`{name}` is not part of the SMT-LIB core");
    }
}

/// A plain postulate of a prelude spelling AT the prelude type is NOT a theory
/// symbol — the exact shape an SMT-LIB script produces with `(declare-sort Nat
/// 0) (declare-fun Nat.add (Nat Nat) Nat)`.
#[test]
fn a_user_postulate_at_the_prelude_type_is_not_marked() {
    let mut env = Env::new();
    theory::install_int_real(&mut env).unwrap();
    postulate(&mut env, theory::NAT, Term::type_(0)).unwrap();
    let nat = Term::cnst(theory::NAT);
    let binop = Term::arrow(nat.clone(), Term::arrow(nat.clone(), nat.clone()));
    assert_eq!(Some(binop.clone()), theory::signature(theory::NAT_ADD), "the exact prelude type");
    postulate(&mut env, theory::NAT_ADD, binop).unwrap();
    postulate(&mut env, theory::NAT2INT, Term::arrow(nat, Term::cnst(theory::INT))).unwrap();
    for name in [theory::NAT, theory::NAT_ADD, theory::NAT2INT] {
        assert!(env.lookup(name).unwrap().is_open());
        assert!(!env.is_theory_symbol(name), "user `{name}` must not carry the theory mark");
    }
}

/// A raw `declare` over a marked name replaces what the installer admitted, so
/// the mark goes with it.
#[test]
fn a_raw_redeclaration_drops_the_mark() {
    let mut env = arith();
    env.declare(
        theory::NAT_ADD.to_string(),
        Decl { ty: Term::type_(0), modality: Modality::Open },
    );
    assert!(!env.is_theory_symbol(theory::NAT_ADD));
    assert!(env.is_theory_symbol(theory::NAT_MUL), "the others keep theirs");
}

#[test]
fn clones_keep_the_mark() {
    let env = arith();
    let c = env.clone();
    assert!(c.is_theory_symbol(theory::NAT_ADD) && c.is_theory_symbol(theory::NAT));
}

/// The bank journal carries the mark: a decoded env has exactly the original's
/// marks (re-derived by replaying through the theory admitter), and a user
/// postulate of the same name stays unmarked across the round trip.
#[test]
fn the_bank_round_trip_preserves_provenance() {
    let env = arith();
    let back = bank_decode(&bank_encode(&env).unwrap()).unwrap();
    for name in ARITH_ONLY {
        assert!(back.is_theory_symbol(name), "`{name}` lost its mark through the bank");
    }
    assert!(
        env.journal().iter().any(|s| matches!(s, AdmissionStep::TheoryPostulate { name, .. } if name == theory::NAT_ADD)),
        "journalled as a theory step"
    );

    let mut user = Env::new();
    theory::install_int_real(&mut user).unwrap();
    postulate(&mut user, theory::NAT, Term::type_(0)).unwrap();
    let back = bank_decode(&bank_encode(&user).unwrap()).unwrap();
    assert!(back.lookup(theory::NAT).is_some());
    assert!(!back.is_theory_symbol(theory::NAT), "a user `Nat` must not come back marked");
    assert!(back.is_theory_symbol(theory::INT));
}

/// Replay re-validates a theory step against the signature table: a crafted
/// journal cannot mark a constant at another type, nor a name the theory does
/// not have.
#[test]
fn a_crafted_theory_step_at_a_foreign_type_is_rejected() {
    // Build a real bank, then splice a forged step in by re-encoding a journal
    // through an env whose admitter would refuse it: simplest is to check the
    // admitter directly via a journal the decoder replays.
    let mut env = Env::new();
    theory::install_int_real(&mut env).unwrap();
    let good = bank_encode(&env).unwrap();
    assert!(bank_decode(&good).is_ok());

    // `Nat.add : Int → Int → Int` is not its signature type.
    let forged = forge(&env, AdmissionStep::TheoryPostulate {
        name: theory::NAT_ADD.into(),
        ty: Term::arrow(
            Term::cnst(theory::INT),
            Term::arrow(Term::cnst(theory::INT), Term::cnst(theory::INT)),
        ),
    });
    assert!(matches!(bank_decode(&forged), Err(BankError::Rejected(_))));
    // A name the theory does not have at all.
    let forged = forge(&env, AdmissionStep::TheoryPostulate {
        name: "foo".into(),
        ty: Term::type_(0),
    });
    assert!(matches!(bank_decode(&forged), Err(BankError::Rejected(_))));
}

/// Encode `env`'s journal plus one extra step as a well-formed bank. The bank
/// codec is private, so go through `bank_encode` on a donor env whose journal
/// is a prefix, then patch: the payload is `count ‖ steps`, so appending a step
/// means re-encoding. We obtain the step's bytes from a donor that legitimately
/// admits a same-shaped `Postulate` and flip its tag (1 → 5).
fn forge(env: &Env, step: AdmissionStep) -> Vec<u8> {
    let AdmissionStep::TheoryPostulate { name, ty } = step else { unreachable!() };
    // Donor: same journal + a plain postulate of (name, ty) — admissible as a
    // user postulate, so `bank_encode`'s self-check passes.
    let mut donor = env.clone();
    postulate(&mut donor, &name, ty).unwrap();
    let mut bytes = bank_encode(&donor).unwrap();
    // The last step starts at payload_end - (1 + 8 + name.len() + ty_bytes).
    // Find its tag by locating the name's length-prefixed bytes from the end.
    let mut needle = (name.len() as u64).to_le_bytes().to_vec();
    needle.extend_from_slice(name.as_bytes());
    let pos = bytes
        .windows(needle.len())
        .rposition(|w| w == needle.as_slice())
        .expect("the appended step's name");
    assert_eq!(bytes[pos - 1], 1, "a Postulate tag precedes it");
    bytes[pos - 1] = 5; // TheoryPostulate
    rehash(bytes)
}

/// Recompute the bank digest after patching the payload (FNV-1a 128 over
/// header-sans-digest ‖ payload — the integrity guard, not a trust boundary).
fn rehash(mut bytes: Vec<u8>) -> Vec<u8> {
    const OFFSET: u128 = 0x6c62272e07bb014262b821756295c58d;
    const PRIME: u128 = 0x0000000001000000000000000000013b;
    let mut h = OFFSET;
    for &b in bytes[..20].iter().chain(&bytes[36..]) {
        h ^= b as u128;
        h = h.wrapping_mul(PRIME);
    }
    bytes[20..36].copy_from_slice(&h.to_le_bytes());
    bytes
}

/// `nat2real`/`wnat2real` are kernel DEFINITIONS through `int2real`: they
/// δ-unfold, and `nat2real n` is definitionally `int2real (nat2int n)`.
#[test]
fn the_real_injections_are_definitions_through_int2real() {
    let mut env = arith();
    postulate(&mut env, "n", Term::cnst(theory::NAT)).unwrap();
    postulate(&mut env, "w", Term::cnst(theory::WNAT)).unwrap();
    for (inj, int_inj, x) in
        [(theory::NAT2REAL, theory::NAT2INT, "n"), (theory::WNAT2REAL, theory::WNAT2INT, "w")]
    {
        let d = env.lookup(inj).unwrap();
        assert!(matches!(d.modality, Modality::Def(_)), "`{inj}` is a definition");
        let lhs = Term::app(Term::cnst(inj), Term::cnst(x));
        let rhs = Term::app(Term::cnst(theory::INT2REAL), Term::app(Term::cnst(int_inj), Term::cnst(x)));
        assert_ne!(lhs, rhs, "syntactically different terms");
        assert!(is_def_eq(&env, &lhs, &rhs), "`{inj} {x}` ≡ `int2real ({int_inj} {x})`");
        assert_eq!(whnf(&env, &lhs), rhs, "head reduction unfolds it");
    }
    // …and survive the bank like any other definition.
    let back = bank_decode(&bank_encode(&env).unwrap()).unwrap();
    assert!(matches!(back.lookup(theory::NAT2REAL).unwrap().modality, Modality::Def(_)));
    // The names stay reserved on the lu-kb prelude.
    assert!(define(&mut env, theory::NAT2REAL, Term::type_(0), Term::cnst("n")).is_err());
}
