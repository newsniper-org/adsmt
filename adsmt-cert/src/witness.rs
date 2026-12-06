//! Theory and instance witnesses carried by certificate steps.
//!
//! These types pin down the *shape* of each theory's witness so a
//! checker can re-verify the theory step. Concrete variants exist
//! for the theories currently active in the default `Solver`
//! roster — EUF, LinArith (LIA/LRA), Arrays, Datatypes, Polite
//! combination, plus the SAT-level DRAT witness used for Boolean
//! unsat. Theories without a pinned witness format (BV / FP /
//! Strings work in progress) take the `Opaque` escape hatch,
//! which is the official representation for theories whose
//! reconstruction format has not been frozen yet.

use adsmt_core::Term;

use crate::canonical::StepId;

/// Witness accompanying a `Theory` step.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum TheoryWitness {
    /// Equality reasoning via congruence and transitivity.
    Euf(EufWitness),
    /// Farkas-style witness for LIA / LRA.
    LinArith(LinArithWitness),
    /// Read-over-write reasoning for the theory of arrays.
    Arrays(ArrayWitness),
    /// Datatype constructor disjointness / injectivity / acyclicity.
    Datatypes(DatatypeWitness),
    /// Cardinality reconciliation under polite combination.
    Polite(PoliteWitness),
    /// SAT-level DRAT proof: the clauses are the input encoded as
    /// i32 DIMACS literals, and `proof` is a sequence of
    /// RUP-derivable steps ending in the empty clause. v0.15
    /// upgrade over `Opaque` for Boolean-prop SAT verdicts.
    ///
    /// `dimacs_bytes` carries the same proof serialized to the
    /// canonical DIMACS-style DRAT byte format (populated by
    /// `adsmt-engine::oxiz_drat::emit_via_oxiz_writer` when the
    /// `oxiz` feature is enabled). Empty when the feature is off.
    ///
    /// `alethe_bytes` / `lfsc_bytes` / `coq_bytes` carry the same
    /// SAT-level unsat verdict serialized via `oxiz-proof`'s
    /// `AletheProof::write` / `LfscProof::write` / `CoqExporter`
    /// (populated by `adsmt-engine::oxiz_proof_emit` when the
    /// `oxiz-proof` feature is enabled). Empty when the feature is
    /// off.
    Drat {
        clauses: Vec<Vec<i32>>,
        proof: crate::drat::DratProof,
        dimacs_bytes: Vec<u8>,
        alethe_bytes: Vec<u8>,
        lfsc_bytes: Vec<u8>,
        coq_bytes: Vec<u8>,
        /// The atom behind each DIMACS variable: variable `i + 1` is
        /// `atoms[i]`.  This is what binds the refutation to the step it
        /// sits in: the checker re-derives the CNF of the step's premises
        /// (`crate::cnf`) and requires every clause of `clauses`, read
        /// through this map, to be one of those clauses.  Empty means
        /// UNBOUND — a certificate written before the map existed — and
        /// an unbound refutation is never counted as re-verified.
        #[serde(default)]
        atoms: Vec<Term>,
    },
    /// A refutation in Res(⊕) — resolution over disjunctions of parity
    /// equations (CDCL(⊕), Beame–Sun arXiv 2605.15002) — bound to the
    /// step's premises by an atom map exactly as [`TheoryWitness::Drat`] is.
    /// Replayed by `recheck`; the rules are the ones proved sound in
    /// `docs/design/CDCL_XOR_LINEAR_STEP.md` (`lin_derivation.rs`, Verus).
    LinRes(LinResWitness),
    /// **CAS delegation** — an algebraic obligation discharged by an untrusted CAS
    /// backend and re-checked by `adsmt-cas::admit`. `class` is the obligation class
    /// (`"ideal-membership"` / `"factorization"` / `"compositeness"` / `"primality"`
    /// / `"diophantine-exists"`), and `proof_json` is a serialized `adsmt_cas::CasProof`
    /// (obligation + witness). It is OFFLINE-re-checkable WITHOUT re-running the CAS
    /// or the solver: `serde_json::from_str::<CasProof>(&proof_json)?.recheck()` runs
    /// the SAME trusted `admit`. `adsmt-cert` stays dependency-light (the payload is
    /// an opaque JSON string here); the re-checker lives in `adsmt-cas`.
    ///
    /// **Consumer rule (load-bearing):** a checker MUST re-verify via
    /// `serde_json::from_str::<adsmt_cas::CasProof>(proof_json)?.recheck()` and MUST
    /// treat the `class` token and any embedded advisory `provenance` as UNTRUSTED
    /// hints — re-derive the class with `classify(&proof.obligation)`, never trust
    /// the wire. A serialized `CasProof` may carry an optional `provenance` (a
    /// backend's step-by-step explanation) INSIDE `proof_json` (not a field of this
    /// variant); it is TEXT for humans and never affects `recheck`.
    Cas { class: String, proof_json: String },
    /// Escape hatch for theories whose witness format is not yet
    /// frozen (e.g. BV/FP/Strings still under design). Carries the
    /// theory kind and a free-form note so a checker can at least
    /// route the verdict to a theory-specific reconstructor.
    Opaque { kind: String, notes: String },
}

/// Congruence-closure witness.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct EufWitness {
    pub steps: Vec<EufStep>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum EufStep {
    /// `t = t` is built in.
    Reflexivity(Term),
    /// An equality drawn from hypotheses or earlier deductions.
    Hypothesis(Term),
    /// `f(s_1, …, s_n) = f(t_1, …, t_n)` from `s_i = t_i`.
    Congruence { head: Term, subs: Vec<EufStep> },
    /// `s = u` from `s = t` and `t = u`.
    Transitive(Box<EufStep>, Box<EufStep>),
    /// `t = s` from `s = t`.
    Symmetric(Box<EufStep>),
}

/// Farkas-style witness for linear arithmetic.
///
/// `bounds` and `farkas` alone show only that the bounds are inconsistent.
/// They do not show that the bounds follow from what the step assumes: an
/// integer solver hands over TIGHTENED bounds (`x > 0` over `Int` becomes
/// `x ≥ 1`), and nothing in those two fields relates `x ≥ 1` to the
/// hypothesis `x > 0` — or relates an invented `x ≤ 0, x ≥ 1` to anything at
/// all. `vars` and `sources` carry that relation, and [`crate::recheck`]
/// checks it: each bound must follow from its source literal (a positive
/// multiple of it, weakened, or rounded to the integers when every variable
/// in it is an `Int`), or the witness is rejected; and each source literal
/// must be one the step's premises assert, or the step counts as unverified.
/// A witness without them can still be re-summed, but it too counts as
/// unverified.
#[derive(Clone, Debug, PartialEq, Eq, Default, serde::Serialize, serde::Deserialize)]
pub struct LinArithWitness {
    pub bounds: Vec<LinearBound>,
    /// Nonnegative multipliers; their dot product with `bounds` must
    /// produce an evidently false bound.
    pub farkas: Vec<i64>,
    /// The term each variable name in `bounds` denotes. Names and terms must
    /// both be unique.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub vars: Vec<(String, Term)>,
    /// For each bound (same index), the asserted literal `(atom, polarity)` it
    /// was derived from, or `None` when it has no single source.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sources: Vec<Option<(Term, bool)>>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LinearBound {
    pub coeffs: Vec<(String, i64)>,
    pub op: BoundOp,
    pub rhs: i64,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum BoundOp { Le, Lt, Eq, Ne, Ge, Gt }

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ArrayWitness {
    pub chain: Vec<ArrayStep>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ArrayStep {
    /// `select(a, i)` term.
    Select { array: Term, index: Term },
    /// `select(store(a, i, v), j)` resolves: same index ⇒ `v`,
    /// otherwise `select(a, j)`.
    ReadOverWrite {
        array: Term,
        write_index: Term,
        write_value: Term,
        read_index: Term,
        indices_equal: bool,
    },
    /// Extensionality witness term.
    Extensionality(Term),
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DatatypeWitness {
    pub kind: DatatypeReason,
    pub constructors: Vec<String>,
    pub focused: Option<Term>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum DatatypeReason {
    /// `C_i(...) ≠ C_j(...)` for distinct constructors.
    Disjointness,
    /// `C(a) = C(b)  ⟹  a = b`.
    Injectivity,
    /// `x ≠ Cons(_, x)` and similar.
    Acyclicity,
    /// `x = C_1(...) ∨ … ∨ x = C_n(...)`.
    CaseSplit,
}

/// Polite combination cardinality witness.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct PoliteWitness {
    pub sort: String,
    /// `None` means ω (stably infinite).
    pub upper_bound: Option<u64>,
}

/// Type-class instance resolution witness.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct InstanceWitness {
    /// Constant name from the instance database, e.g. `Functor_List`.
    pub instance_id: String,
    /// Sub-proofs for conditional instance premises.
    pub sub_proofs: Vec<StepId>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn opaque_witness_is_simple() {
        let w = TheoryWitness::Opaque {
            kind: "BV".into(),
            notes: "bit-blasting not yet implemented".into(),
        };
        if let TheoryWitness::Opaque { kind, .. } = w {
            assert_eq!(kind, "BV");
        } else {
            panic!("expected opaque");
        }
    }

    #[test]
    fn polite_omega_marker() {
        let p = PoliteWitness { sort: "Int".into(), upper_bound: None };
        assert!(p.upper_bound.is_none());
    }
}

/// A parity equation `x_{v1} ⊕ … ⊕ x_{vk} = rhs` over DIMACS-numbered atoms.
/// `vars` is strictly increasing (a set); a single variable with `rhs = true`
/// is the literal `x`, with `rhs = false` the literal `¬x`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LinEq {
    pub vars: Vec<u32>,
    pub rhs: bool,
}

/// One line of a Res(⊕) refutation; each yields a clause (a disjunction of
/// [`LinEq`]) appended to the derived list. `i`, `j` index earlier lines.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum LinStep {
    /// A clause of the CNF of the premises (signed DIMACS literals).
    Cnf(Vec<i32>),
    /// The parity constraint `⊕ vars = rhs`, justified because every one of
    /// the `2^(k-1)` clauses that forbid the wrong-parity assignments is a
    /// clause of the CNF of the premises (`k = vars.len()`, at most 12).
    Xor { vars: Vec<u32>, rhs: bool },
    /// Pivot resolution: drop equation `pi` of line `i` and `pj` of line
    /// `j`, add their sum (symmetric difference of vars, xor of rhs).
    Res { i: u32, pi: u32, j: u32, pj: u32 },
    /// Drop equation `p` of line `i`, which has no variables and `rhs = true`
    /// (`0 = 1`, false under every assignment).
    Drop { i: u32, p: u32 },
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LinResWitness {
    /// Variable `i + 1` is `atoms[i]`.
    pub atoms: Vec<Term>,
    pub steps: Vec<LinStep>,
}
