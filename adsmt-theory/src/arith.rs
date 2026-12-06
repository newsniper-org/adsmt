//! Linear integer / real arithmetic (LIA / LRA).
//!
//! Two complementary strategies:
//!
//! 1. **Single-variable bound propagation** on `(op x k)` where `x`
//!    is a variable and `k` an integer/real literal. Tracks
//!    per-variable lower / upper bounds; conflict when a lower
//!    bound exceeds the upper bound. LIA tightens strict
//!    inequalities to non-strict via integer semantics
//!    (`x > k` ⇔ `x ≥ k+1`).
//!
//! 2. **Fourier-Motzkin** on two-variable forms
//!    `(op (+ x y) k)`, `(op (- x y) k)`, and bare `(op x y)`.
//!    Cross-pair elimination derives transitive chains
//!    (e.g. `x ≤ y, y ≤ z` → `x ≤ z`) and surfaces self-loop
//!    conflicts (`x − x ≤ −1`). Bound-driven propagation
//!    converts two-var constraints to tightened single-var
//!    bounds whenever one variable's bound is already known.
//!
//! 3. **Compound linear-equality normalization** (#348). For an
//!    equality whose operands the shape handlers above do not
//!    claim, both sides are reduced to `Σ cᵢ·xᵢ + c` (see
//!    [`LinArith::linearize`]) and the difference inspected: a
//!    zero-variable residue `c ≠ 0` (`(= 4 (- j j))` ⤳ `4 = 0`)
//!    or a single-variable `c1·x + c = 0` with `c1 ∤ c` under LIA
//!    (`(= i (+ (+ j j) (- i 3)))` ⤳ `2j = 3`) is a genuine
//!    conflict; a solvable single-variable form pins `x` to its
//!    integer value. ≥2-variable / non-integer-LRA / non-linear
//!    shapes fall through to UF — sound, just incomplete (the
//!    residual general-LIA gap the simplex backend below closes).
//!
//! Simplex tableau (`adsmt-theory::arith_simplex`) is the
//! eventual strategic backend for multi-coefficient inequalities;
//! integration with this theory's assert/check path lands
//! alongside this FM work.
//!
//! Built-in comparison operators:
//! - `(<= x k)`, `(< x k)`, `(>= x k)`, `(> x k)`
//! - `(<= (+ x y) k)`, `(<= (- x y) k)`, `(<= x y)` plus
//!   strict / reversed variants for two-variable forms

use std::collections::{BTreeMap, HashMap};

use adsmt_cert::witness::{
    BoundOp, LinArithWitness, LinearBound, PoliteWitness, TheoryWitness,
};
use adsmt_core::{Term, TermInner, Type};

use crate::trait_::{AssertResult, CheckResult, Literal, Theory};

pub type BoundValue = (i128, bool);

/// An asserted literal `(atom, polarity)`: what a Farkas bound cites as its
/// source, so `adsmt-cert` can check the bound follows from a premise.
type Src = (Term, bool);

/// One bound of a Farkas combination, `Σ coeffs ⋈ k`, with the asserted
/// literal it follows from (`None`: no single literal — the witness then
/// re-checks as unverified).
///
/// A stored bound keeps the leaves it is the sum of (each with multiplier
/// 1): one leaf for an asserted bound, the two-var entry's leaves plus the
/// other variable's bound's leaves for a bound propagation DERIVED. A
/// conflict between two stored bounds is then a Farkas combination of
/// asserted literals, which `adsmt-cert` can check bound by bound, instead
/// of a pair of derived bounds nothing ties to a premise.
#[derive(Clone, Debug)]
struct Leaf {
    coeffs: Vec<(String, i128)>,
    op: &'static str, // "<=" | "<" | ">=" | ">"
    k: i128,
    src: Option<Src>,
}

/// The leaves a stored bound is the sum of; see [`Leaf`].
type Why = std::sync::Arc<[Leaf]>;

/// The most leaves a derived bound keeps. Past it the bound has no
/// provenance, and a conflict it takes part in re-checks as unverified.
const MAX_LEAVES: usize = 64;

/// Per-variable bounds, stored as `(lower_inclusive, upper_inclusive)`.
#[derive(Clone, Debug)]
#[derive(Default)]
struct Bounds {
    /// `(value, strict)`: when `strict`, the variable must be strictly above the value.
    lower: Option<BoundValue>,
    upper: Option<BoundValue>,
    /// The leaves (asserted bounds with their literals) `lower` / `upper`
    /// is the sum of; see [`Leaf`].
    lower_why: Option<Why>,
    upper_why: Option<Why>,
}


/// A two-variable linear inequality `x + sign*y op k` recorded for
/// Fourier-Motzkin elimination. `sign` is `+1` or `-1`; LinArith
/// runs FM both via single-variable bound propagation
/// (`propagate_two_var_via_bounds`) and via cross-pair elimination
/// of the recorded `TwoVar`s.
#[derive(Clone, Debug)]
struct TwoVar {
    x: String,
    y: String,
    /// `+1` for `x + y`, `-1` for `x - y`. Multiplies the `y` term.
    sign: i128,
    op: &'static str, // "<=" | "<" | ">=" | ">"
    k: i128,
    /// Which ASSERTED entries this one is a nonnegative combination of,
    /// as indices into `two_vars` — an index repeated `n` times means a
    /// multiplier of `n`. An asserted entry's provenance is itself.
    ///
    /// Fourier–Motzkin elimination adds two constraints together, so
    /// concatenating the parents' provenance IS the Farkas combination.
    /// Without it the theory could say a cycle was infeasible but not
    /// which assertions made it so.
    ///
    /// `Arc<[usize]>` because `fm_cross_eliminate` clones the whole
    /// `two_vars` vector once per pass: a `Vec` here would make every
    /// pass copy every provenance, while an `Arc` clone is a pointer
    /// bump.
    origin: std::sync::Arc<[usize]>,
    /// The literal this entry was asserted from; `None` for an entry
    /// Fourier–Motzkin derived (its provenance is `origin`).
    src: Option<Src>,
}

pub struct LinArith {
    name_: &'static str,
    bounds: HashMap<String, Bounds>,
    two_vars: Vec<TwoVar>,
    /// Asserted variable-vs-literal **disequalities** `v ≠ k`. Over LIA
    /// these close the singleton gap: when the bounds pin `v` to the
    /// single integer `k` (`0<v<2` ⟹ `v∈[1,1]`), the disequality
    /// `v ≠ 1` is a conflict — the integrality (`IntegerLike(Int)`) is
    /// what makes the open interval a singleton, so this is the type
    /// relation deciding. Scoped alongside `bounds`/`two_vars`.
    diseqs: Vec<(String, i128)>,
    /// Asserted variable-vs-variable **disequalities** `x ≠ y`. A var-var
    /// disequality is a *disjunction* of strict bounds (`x−y ≤ −1 ∨ x−y ≥ 1`)
    /// a single bound store can't carry, but it DOES conflict when the two-var
    /// closure pins the pair to equality: `x ≤ y ∧ y ≤ x` forces `x = y`, which
    /// `x ≠ y` contradicts (antisymmetry). Recorded canonically (smaller name
    /// first) and checked in `var_diseq_conflict`. Scoped like the others.
    var_diseqs: Vec<(String, String)>,
    conflict: Option<TheoryWitness>,
    /// #351 — a *soundness backstop* for the hand-rolled propagator's
    /// incompleteness. The bound + two-var FM pool can represent only
    /// single-variable bounds and two-variable (in)equalities; a genuinely
    /// multi-variable linear constraint (e.g. `x + y = z`, `x + y + z ≤ 5`,
    /// or a fractional LRA bound `2x = 3`) has no slot, so `assert` drops it
    /// (`Ignored`). Dropping a constraint is sound for *Unsat* but DESTROYS
    /// *Sat* — see [[feedback_soundness_opaque_fallback]]: a path that ignored
    /// any constraint may answer Unsat/Unknown but NEVER a confident Sat.
    /// When a drop happens this records *why*, and [`check`](Self::check)
    /// downgrades an otherwise-`Sat` verdict to `Unknown` (the AFT discipline:
    /// offer `PossiblySat`, not `DefiniteSat`). `lu-smt`'s OxiZ delegation —
    /// z3-parity-complete on linear arithmetic — then recovers the precise
    /// verdict; the bare native engine stays sound at `Unknown`. Scoped
    /// alongside `bounds`/`two_vars` so a `pop` un-drops the constraint.
    incomplete: Option<String>,
    /// #N3 — Nelson-Oppen INTERFACE VARIABLES: a canonical arithmetic variable
    /// name for each Int/Real-sorted term the linear parser cannot decompose.
    ///
    /// `parse_comparison` accepts only a bare `Var` against an integer literal,
    /// and `parse_sum_comparison` only two-variable forms. An operand that is a
    /// UF APPLICATION — `height(x)`, `%I(p)`, `seq_len(s)` — matches neither, so
    /// the whole atom used to be `Ignored` and its bound was lost. Measured on
    /// the 209-row lu-kb corpus, that single gap accounted for 59 of the 119
    /// native abstains (`<=` 42, `<` 22, `>=` 11, `>` 5). It is the native twin
    /// of the delegated engine's #429, whose fix was exactly this: admit a
    /// foreign sorted term as an interface variable rather than dropping the
    /// atom that mentions it.
    ///
    /// Keyed by `Term`, whose `Hash`/`Eq` are hash-cons pointer identity — so
    /// two structurally equal operands get the SAME name and their bounds
    /// combine, while two merely-equal-in-the-model terms (`height(a)` and
    /// `height(b)` under `a = b`) get DIFFERENT names. The latter is a MISSED
    /// conflict, never a fabricated one: the bounds this store carries are
    /// facts about the term's real value whatever the function is.
    ///
    /// Deliberately NOT scope-rolled. It is a naming cache, not state: the same
    /// term must map to the same name for the life of the solver, and a `pop`
    /// that forgot a name would silently split one variable into two. The
    /// BOUNDS keyed by those names are scope-rolled as they always were.
    iface_names: HashMap<Term, String>,
    /// The other direction: the term each variable name denotes (source
    /// variables included). A Farkas witness carries it so `adsmt-cert` can
    /// relate the witness's bounds to the asserted literals. Like
    /// `iface_names`, a naming cache: never scope-rolled.
    key_terms: HashMap<String, Term>,
    /// The literal [`Theory::assert`] last processed, so every bound or
    /// two-var entry recorded on its behalf can name it as its source.
    /// `check` resets it to `None`: the bounds its propagation records are
    /// derived, not asserted. (Only `assert` and `check` record bounds.)
    cur_src: Option<Src>,
    /// Set by two-var propagation just before it records a DERIVED bound:
    /// the leaves that bound is the sum of. [`Self::record_bound`] takes it.
    pending_why: Option<Why>,
    #[allow(clippy::type_complexity)]
    scope_stack: Vec<(
        HashMap<String, Bounds>,
        Vec<TwoVar>,
        Vec<(String, i128)>,
        Vec<(String, String)>,
        Option<String>,
        Vec<Deferred>,
    )>,
    /// Multi-variable linear literals the pool cannot store, kept so `check`
    /// can ask whether the single-variable bounds already ENTAIL them (see
    /// [`Deferred`]). One that is not entailed arms `incomplete` exactly as
    /// dropping it used to. Scoped alongside `bounds`.
    deferred: Vec<Deferred>,
}

/// A dropped multi-variable literal `Σ cᵢ·xᵢ + c ⋈ 0` (`⋈` one of
/// `>= > <= <`, or `!=` for a disequality), its polarity already folded in.
///
/// The pool stores single-variable bounds and two-variable entries only, so
/// such a literal used to arm the incompleteness backstop at once — even when
/// it says nothing the bounds do not already say. The lowering's closed-sum
/// bound is the measured case: `n : Nat`, `w : WNat` make
/// `w + w + (if v > w then n else w) ≥ 0` true, but its lifted branch atom
/// `n + 2·w ≥ 0` is two-variable with a coefficient, was dropped, and turned
/// the `sat` of `(w + w) + (if v > w then n else w) = 0` into `unknown`.
///
/// Dropping a literal is harmless when every assignment within the stored
/// bounds satisfies it: any model of the stored constraints (the bounds are
/// among them) satisfies the literal too, so nothing was lost. `check`
/// evaluates the interval of `Σ cᵢ·xᵢ + c` over the bounds and arms the
/// backstop only for a literal that interval does not decide true. This
/// never adds a conflict; it only declines to arm the backstop for a
/// literal that is provably redundant.
#[derive(Clone, Debug)]
struct Deferred {
    coeffs: BTreeMap<String, i128>,
    c: i128,
    op: &'static str,
    /// The `incomplete` reason to arm if the literal is not entailed.
    reason: String,
}

impl LinArith {
    pub fn lia() -> Self {
        Self { name_: "LIA", bounds: HashMap::new(), two_vars: Vec::new(),
               diseqs: Vec::new(), var_diseqs: Vec::new(), conflict: None,
               incomplete: None, iface_names: HashMap::new(), key_terms: HashMap::new(),
               cur_src: None, pending_why: None, scope_stack: Vec::new(), deferred: Vec::new() }
    }
    pub fn lra() -> Self {
        Self { name_: "LRA", bounds: HashMap::new(), two_vars: Vec::new(),
               diseqs: Vec::new(), var_diseqs: Vec::new(), conflict: None,
               incomplete: None, iface_names: HashMap::new(), key_terms: HashMap::new(),
               cur_src: None, pending_why: None, scope_stack: Vec::new(), deferred: Vec::new() }
    }

    /// An arithmetic atom is about to be dropped. If the reason is that WE
    /// could not represent it — a numeral outside `i128`, or a constant that
    /// overflowed while linearising — arm the backstop; a `Sat` built on a
    /// dropped constraint of ours is the forbidden direction. An atom that is
    /// simply not linear (a UF application) stays a sound UF literal.
    fn arm_if_dropped_arith(&mut self, t: &Term, what: &str) {
        if has_unrepresentable_numeral(t) {
            self.note_incomplete(|| {
                format!("{what} `{t}` carries a numeral the bound store cannot hold")
            });
        } else if Self::operand_overflow(t) {
            self.note_incomplete(|| format!("{what} `{t}`: a constant left i128 while linearising"));
        } else if let Some(h) = unimplemented_arith_head(t) {
            self.note_incomplete(|| {
                format!("{what} `{t}` applies `{h}`, which no theory here interprets")
            });
        } else if has_nonlinear_product(t) {
            self.note_incomplete(|| format!("{what} `{t}` contains a nonlinear product"));
        }
    }

    /// A derived value left `i128`. The derivation is DROPPED and the
    /// backstop armed — never wrapped.
    ///
    /// Release builds do not check overflow (`Cargo.toml` `[profile.release]`
    /// sets only `lto`), so `k - sign·y` and `k + 1` silently wrapped, and a
    /// wrapped constant is a bound nobody asserted. Measured, both directions
    /// went wrong: `x + y ≤ 1 ∧ y ≥ -(2^127-1) ∧ x ≥ 0` derived `x ≤ i128::MIN`
    /// and closed as a false `unsat`; `x > i128::MAX ∧ x < 0` tightened to
    /// `x ≥ i128::MIN` and came back a false `sat`. The verus prelude carries
    /// `2^127`/`2^128-1` constants, so this is not a synthetic corner.
    fn note_overflow(&mut self, where_: &str) {
        self.note_incomplete(|| format!("{where_}: a derived constant left i128"));
    }

    /// Record that an arithmetic constraint was dropped because the
    /// hand-rolled pool can't represent it (see [`incomplete`](Self::incomplete)).
    /// Keeps the *first* reason — that's the constraint closest to the live
    /// assertion the user would recognise. Cheap: the closure runs only on the
    /// (cold) first drop.
    fn note_incomplete(&mut self, reason: impl FnOnce() -> String) {
        self.incomplete.get_or_insert_with(reason);
    }

    /// A multi-variable linear literal the pool cannot store: keep it as a
    /// [`Deferred`] for `check` to test against the bounds, or — when it does
    /// not reduce to `Σ cᵢ·xᵢ + c ⋈ 0` — arm the backstop now, as before.
    ///
    /// The result is what `assert` answers: a deferred literal is
    /// `Accepted` — its meaning is now held, and `check` either finds it
    /// entailed or arms the backstop itself — while one that could not be
    /// deferred stays `Ignored`, as before.
    fn defer_multivar(&mut self, lit: &Literal, eq: bool, reason: String) -> AssertResult {
        let form = (|| {
            let (op, a, b) = if eq {
                let (a, b) = lit.term.dest_eq()?;
                // only a disequality is deferred (an equality is two bounds,
                // and its drop path is a different one)
                if lit.polarity {
                    return None;
                }
                ("!=", a, b)
            } else {
                let (op, a, b) = dest_comparison(&lit.term)?;
                let op = if lit.polarity { op } else { negate_cmp(op)? };
                (op, a, b)
            };
            let (ma, ca) = Self::linearize(&a)?;
            let (mb, cb) = Self::linearize(&b)?;
            let c = ca.checked_sub(cb)?;
            let mut diff = ma;
            for (k, v) in mb {
                let e = diff.entry(k).or_insert(0);
                *e = e.checked_sub(v)?;
            }
            diff.retain(|_, v| *v != 0);
            Some(Deferred { coeffs: diff, c, op, reason: reason.clone() })
        })();
        match form {
            Some(d) => {
                self.deferred.push(d);
                AssertResult::Accepted
            }
            None => {
                self.note_incomplete(|| reason);
                AssertResult::Ignored
            }
        }
    }

    /// The interval of `Σ cᵢ·xᵢ + c` over the stored bounds, as
    /// `(lower, upper)`, each `(value, strict)` or `None` when unbounded on
    /// that side (or on overflow).
    fn deferred_range(&self, d: &Deferred) -> (Option<BoundValue>, Option<BoundValue>) {
        let mut lo: Option<BoundValue> = Some((d.c, false));
        let mut hi: Option<BoundValue> = Some((d.c, false));
        for (x, &k) in &d.coeffs {
            let b = self.bounds.get(x);
            let (xl, xu) = (b.and_then(|b| b.lower), b.and_then(|b| b.upper));
            // `k·x` is bounded below by `k·lower(x)` when k > 0, `k·upper(x)` when k < 0.
            let (for_lo, for_hi) = if k > 0 { (xl, xu) } else { (xu, xl) };
            lo = match (lo, for_lo) {
                (Some((s, st)), Some((v, vs))) => {
                    k.checked_mul(v).and_then(|p| s.checked_add(p)).map(|n| (n, st || vs))
                }
                _ => None,
            };
            hi = match (hi, for_hi) {
                (Some((s, st)), Some((v, vs))) => {
                    k.checked_mul(v).and_then(|p| s.checked_add(p)).map(|n| (n, st || vs))
                }
                _ => None,
            };
        }
        (lo, hi)
    }

    /// Does every assignment within the stored bounds satisfy `d`?
    fn deferred_entailed(&self, d: &Deferred) -> bool {
        let (lo, hi) = self.deferred_range(d);
        // `lo = (v, strict)`: the expression is ≥ v, or > v when strict.
        let above = |z: i128, strict_needed: bool| match lo {
            Some((v, st)) => v > z || (v == z && (!strict_needed || st)),
            None => false,
        };
        let below = |z: i128, strict_needed: bool| match hi {
            Some((v, st)) => v < z || (v == z && (!strict_needed || st)),
            None => false,
        };
        match d.op {
            ">=" => above(0, false),
            ">" => above(0, true),
            "<=" => below(0, false),
            "<" => below(0, true),
            "!=" => above(0, true) || below(0, true),
            _ => false,
        }
    }

    /// Count the distinct variables in an arithmetic *atom* (a comparison or
    /// equality over Int/Real) by linearizing `lhs − rhs` to `Σ cᵢ·xᵢ + c` and
    /// counting the non-zero `cᵢ`. Returns `None` when the atom is not a
    /// recognizable *linear-arithmetic* comparison/equality — i.e. it's
    /// genuinely another theory's literal (`(= (f x) 5)` for UF), so dropping
    /// it from LIA is sound and must NOT trip the incompleteness backstop.
    /// `Some(0|1)` is representable (a ground (dis)equation or a single-var
    /// bound); `Some(n) for n ≥ 2` is the multi-variable case the pool can't
    /// carry.
    fn arith_atom_arity(t: &Term) -> Option<usize> {
        let TermInner::App(outer, rhs) = t.kind() else { return None; };
        let TermInner::App(head, lhs) = outer.kind() else { return None; };
        let TermInner::Const(c) = head.kind() else { return None; };
        if !matches!(
            c.name.as_str(),
            "<=" | "<" | ">=" | ">" | "=" | "le" | "lt" | "ge" | "gt" | "eq"
        ) {
            return None;
        }
        let (ma, _) = Self::linearize(lhs)?;
        let (mb, _) = Self::linearize(rhs)?;
        let mut diff = ma;
        for (k, v) in mb {
            // The exact coefficient is irrelevant — only zero-vs-non-zero
            // matters for the var count — so an overflow conservatively keeps
            // the variable (a non-zero coefficient).
            let e = diff.entry(k).or_insert(0);
            *e = e.checked_sub(v).unwrap_or(1);
        }
        diff.retain(|_, v| *v != 0);
        Some(diff.len())
    }

    /// `true` when `lit.term` is a linear-arithmetic atom with ≥ 2 distinct
    /// variables — the multi-variable shape the hand-rolled pool can't
    /// represent. Used at the `assert` drop points to arm the incompleteness
    /// backstop only for genuinely-arithmetic constraints.
    fn is_multivar_arith(term: &Term) -> bool {
        matches!(Self::arith_atom_arity(term), Some(n) if n >= 2)
    }

    // === v0.19 C.2 — public introspection API ===

    /// Return the currently-tightest `(lower, upper)` bound pair
    /// for `var`. `None` for either side means no bound is
    /// currently in scope.
    ///
    /// The tuple represents `(lower_inclusive_or_none,
    /// upper_inclusive_or_none)`. Strict bounds are recorded
    /// internally with a `strict` flag; this introspection method
    /// flattens them via LIA semantics (`x > k` ⇒ `x ≥ k+1`).
    /// For LRA the strict flag is folded in by returning the
    /// inclusive value of the strict literal — callers that need
    /// to distinguish strict vs non-strict should use
    /// [`Self::tight_bounds_strict`] instead.
    pub fn tight_bounds(&self, var: &str) -> (Option<i128>, Option<i128>) {
        match self.bounds.get(var) {
            None => (None, None),
            Some(b) => {
                let lo = b.lower.map(|(v, _)| v);
                let up = b.upper.map(|(v, _)| v);
                (lo, up)
            }
        }
    }

    /// Strict-aware variant of [`Self::tight_bounds`].
    ///
    /// Each side of the returned tuple is `Option<(value,
    /// strict)>` where `strict = true` means the bound is
    /// exclusive (matches `x > k` / `x < k`).
    pub fn tight_bounds_strict(
        &self,
        var: &str,
    ) -> (Option<BoundValue>, Option<BoundValue>) {
        match self.bounds.get(var) {
            None => (None, None),
            Some(b) => (b.lower, b.upper),
        }
    }

    /// Number of recorded two-variable constraints (FM input
    /// candidates + cross-pair-derived). Useful for
    /// benchmarking the FM closure's reach.
    pub fn two_var_count(&self) -> usize {
        self.two_vars.len()
    }

    /// Return every variable that currently has at least one
    /// bound recorded (lower, upper, or both). The set is the
    /// FM closure's "footprint" — the variables LinArith
    /// reasoning has touched. Order is unspecified.
    pub fn bound_variables(&self) -> impl Iterator<Item = &str> {
        self.bounds.keys().map(|s| s.as_str())
    }

    /// Recognise two-variable inequality forms. Returns
    /// `(x_name, y_coeff_sign, y_name, op, k)` where `y_coeff_sign`
    /// is `+1` for `(+ x y)` style and `-1` for `(- x y)` style.
    /// The recorded `TwoVar.k` always represents the inequality
    /// `x + y_sign * y op k`.
    ///
    /// Forms recognised:
    /// - `(<= (+ x y) k)` → `(x, +1, y, "<=", k)`
    /// - `(<= (- x y) k)` → `(x, -1, y, "<=", k)`
    /// - `(<= x y)` → treated as `x - y <= 0`
    fn parse_sum_comparison(t: &Term) -> Option<(String, i128, String, &'static str, i128)> {
        let TermInner::App(outer, rhs) = t.kind() else { return None; };
        let TermInner::App(head, lhs) = outer.kind() else { return None; };
        let TermInner::Const(c) = head.kind() else { return None; };
        let op = match c.name.as_str() {
            "<=" | "le" => "<=",
            "<"  | "lt" => "<",
            ">=" | "ge" => ">=",
            ">"  | "gt" => ">",
            _ => return None,
        };
        // Form 1: `(<= x y)` — bare variable-variable comparison.
        if let Some(k) = Self::int_lit(rhs)
            && let (TermInner::Var(vx), TermInner::Var(vy)) = (lhs.kind(), rhs.kind())
        {
            // Should not actually reach — rhs is the literal — but
            // covers the malformed-shape case defensively.
            return Some((vx.name.clone(), -1, vy.name.clone(), op, k));
        }
        if let (TermInner::Var(vx), TermInner::Var(vy)) = (lhs.kind(), rhs.kind()) {
            // `(<= x y)` ≡ `x - y <= 0`
            return Some((vx.name.clone(), -1, vy.name.clone(), op, 0));
        }
        let k = Self::int_lit(rhs)?;
        // Form 2: `(<= (+ x y) k)` or `(<= (- x y) k)`.
        if let TermInner::App(plus_outer, y) = lhs.kind()
            && let TermInner::App(plus_head, x) = plus_outer.kind()
            && let TermInner::Const(pc) = plus_head.kind()
            && let (TermInner::Var(vx), TermInner::Var(vy)) = (x.kind(), y.kind())
        {
            let sign = match pc.name.as_str() {
                "+" => 1i128,
                "-" => -1i128,
                _ => return None,
            };
            return Some((vx.name.clone(), sign, vy.name.clone(), op, k));
        }
        None
    }

    /// Apply Fourier-Motzkin via single-variable bound propagation.
    /// For each `x + sign*y op k` constraint, use the existing bound
    /// on one variable to derive a tighter bound on the other.
    /// Returns `Some(witness)` on infeasibility.
    fn propagate_two_var_via_bounds(&mut self) -> Option<TheoryWitness> {
        let snapshot = self.two_vars.clone();
        for (idx, tv) in snapshot.iter().enumerate() {
            // Conceptual: `x op (k - sign*y)`.
            // To bound `x` we need bound on `sign*y`; to bound `y`
            // we need bound on `x`.
            //
            // For `x + sign*y <= k`:
            //   if sign = +1, need y_lo to derive x_up: x <= k - y_lo
            //   if sign = -1, need y_up to derive x_up: x <= k + y_up
            //   Symmetric for y.
            // Combined: pick the "low extreme of sign*y" — that is,
            //   sign=+1 → y_lo (lowest value y can be → highest sign*y? no, lowest sign*y)
            //   actually `sign * y_lo` IS the lowest value of sign*y
            //   when sign=+1 (y small ⇒ sign*y small). When sign=-1,
            //   sign*y = -y; -y is smallest when y is largest, so we
            //   need y_up.
            let (y_for_x_le, x_for_y_le, y_for_x_ge, x_for_y_ge) = if tv.sign > 0 {
                // x_up uses y_lo, y_up uses x_lo
                (
                    self.bounds.get(&tv.y).and_then(|b| b.lower).map(|(v, _)| v),
                    self.bounds.get(&tv.x).and_then(|b| b.lower).map(|(v, _)| v),
                    self.bounds.get(&tv.y).and_then(|b| b.upper).map(|(v, _)| v),
                    self.bounds.get(&tv.x).and_then(|b| b.upper).map(|(v, _)| v),
                )
            } else {
                // x_up uses y_up (because sign*y = -y), y_up uses x_lo
                (
                    self.bounds.get(&tv.y).and_then(|b| b.upper).map(|(v, _)| v),
                    self.bounds.get(&tv.x).and_then(|b| b.lower).map(|(v, _)| v),
                    self.bounds.get(&tv.y).and_then(|b| b.lower).map(|(v, _)| v),
                    self.bounds.get(&tv.x).and_then(|b| b.upper).map(|(v, _)| v),
                )
            };
            // The leaves of the bound each of the four reads came from, in
            // the same order: a bound derived here is the sum of `tv` and
            // that bound (multipliers 1, 1), and records exactly that.
            let lower_why = |v: &str| self.bounds.get(v).and_then(|b| b.lower_why.clone());
            let upper_why = |v: &str| self.bounds.get(v).and_then(|b| b.upper_why.clone());
            let (why_x_le, why_y_le, why_x_ge, why_y_ge) = if tv.sign > 0 {
                (lower_why(&tv.y), lower_why(&tv.x), upper_why(&tv.y), upper_why(&tv.x))
            } else {
                (upper_why(&tv.y), lower_why(&tv.x), lower_why(&tv.y), upper_why(&tv.x))
            };
            match tv.op {
                "<=" | "<" => {
                    let strict_op = tv.op;
                    if let Some(y_v) = y_for_x_le {
                        // x <= k - sign*y_v
                        match derive_bound(tv.k, tv.sign, y_v) {
                            Some(bound) => {
                                self.pending_why = self.derived_why(idx, why_x_le.as_ref());
                                if let Some(w) = self.record_bound(tv.x.clone(), strict_op, bound) {
                                    return Some(w);
                                }
                            }
                            None => self.note_overflow("two-var propagation"),
                        }
                    }
                    if let Some(x_v) = x_for_y_le {
                        // sign*y <= k - x_v ; if sign=+1, y <= k - x_v
                        // if sign=-1, -y <= k - x_v ⇒ y >= x_v - k.
                        let target = tv.k.checked_sub(x_v).and_then(|bound_raw| {
                            if tv.sign > 0 {
                                Some((strict_op, bound_raw))
                            } else {
                                // negate op since we multiply by -1
                                let neg = match strict_op {
                                    "<=" => ">=",
                                    "<" => ">",
                                    _ => return None,
                                };
                                bound_raw.checked_neg().map(|k| (neg, k))
                            }
                        });
                        match target {
                            Some((target_op, target_k)) => {
                                self.pending_why = self.derived_why(idx, why_y_le.as_ref());
                                if let Some(w) = self.record_bound(tv.y.clone(), target_op, target_k) {
                                    return Some(w);
                                }
                            }
                            None => self.note_overflow("two-var propagation"),
                        }
                    }
                }
                ">=" | ">" => {
                    let strict_op = tv.op;
                    if let Some(y_v) = y_for_x_ge {
                        match derive_bound(tv.k, tv.sign, y_v) {
                            Some(bound) => {
                                self.pending_why = self.derived_why(idx, why_x_ge.as_ref());
                                if let Some(w) = self.record_bound(tv.x.clone(), strict_op, bound) {
                                    return Some(w);
                                }
                            }
                            None => self.note_overflow("two-var propagation"),
                        }
                    }
                    if let Some(x_v) = x_for_y_ge {
                        let target = tv.k.checked_sub(x_v).and_then(|bound_raw| {
                            if tv.sign > 0 {
                                Some((strict_op, bound_raw))
                            } else {
                                let neg = match strict_op {
                                    ">=" => "<=",
                                    ">" => "<",
                                    _ => return None,
                                };
                                bound_raw.checked_neg().map(|k| (neg, k))
                            }
                        });
                        match target {
                            Some((target_op, target_k)) => {
                                self.pending_why = self.derived_why(idx, why_y_ge.as_ref());
                                if let Some(w) = self.record_bound(tv.y.clone(), target_op, target_k) {
                                    return Some(w);
                                }
                            }
                            None => self.note_overflow("two-var propagation"),
                        }
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// Cross-pair Fourier-Motzkin: combine two `TwoVar` constraints
    /// to eliminate a shared variable. Each `TwoVar` represents
    /// `x + sign * y op k`. To eliminate the middle variable by
    /// addition, we require `a.y == b.x` AND `a.sign == -1` so that
    /// `a.sign * y_mid + 1 * y_mid = 0`. Derived constraint:
    /// `a.x + b.sign * b.y  op  a.k + b.k`.
    ///
    /// Iterates a small fixed number of passes so the closure
    /// stabilises before checking for conflict. Two guards prevent
    /// runaway growth around cycles like `x ≤ y ≤ z ≤ x − 1` (which
    /// would otherwise emit `x − x ≤ −1`, `≤ −2`, `≤ −3`, …):
    ///
    /// 1. **Tightness**: a derived `TwoVar` is only added if it is
    ///    strictly tighter than every existing entry with the same
    ///    `(x, y, sign, op)`. A weaker or equal constraint is
    ///    redundant and skipped.
    /// 2. **Eager self-loop conflict**: as soon as a self-loop entry
    ///    (`x == y` with `1 + sign == 0`) becomes infeasible, return
    ///    the witness immediately. No need to finish the closure.

    /// Push an ASSERTED two-var constraint, stamping its provenance as
    /// itself. Every `two_vars` entry then answers "which assertions am
    /// I a combination of?" — derived entries by concatenation, asserted
    /// ones by pointing at themselves.
    fn push_asserted_two_var(&mut self, mut tv: TwoVar) {
        // `pair_bound_groups` must negate `k` to canonicalise a mirrored
        // pair, and `-i128::MIN` does not exist — such an entry can never
        // take part in a conflict check, so `check` must not claim Sat.
        if tv.k == i128::MIN {
            self.note_overflow("two-var constant at i128::MIN");
        }
        let idx = self.two_vars.len();
        tv.origin = std::sync::Arc::from(vec![idx]);
        tv.src = self.cur_src.clone();
        self.two_vars.push(tv);
    }


    /// The leaves of `two_vars[idx]`: itself, citing its literal, when it was
    /// asserted; the asserted entries it is the sum of (`origin`) when
    /// Fourier–Motzkin derived it. Under LIA a strict entry is given in its
    /// integer-tightened form (`< k` as `≤ k−1`), the form the bound store
    /// reasons with and the one `adsmt-cert` re-derives by rounding.
    fn tv_leaves(&self, idx: usize) -> Option<Vec<Leaf>> {
        let tv = self.two_vars.get(idx)?;
        let mut out = Vec::with_capacity(tv.origin.len());
        for &i in tv.origin.iter() {
            let a = self.two_vars.get(i)?;
            // An `origin` names only asserted entries, each its own origin.
            if a.origin.len() != 1 || a.origin[0] != i {
                return None;
            }
            let (op, k) = match (self.name_ == "LIA", a.op) {
                (true, "<") => ("<=", a.k.checked_sub(1)?),
                (true, ">") => (">=", a.k.checked_add(1)?),
                (_, op) => (op, a.k),
            };
            out.push(Leaf { coeffs: vec![(a.x.clone(), 1), (a.y.clone(), a.sign)], op, k, src: a.src.clone() });
        }
        Some(out)
    }

    /// The leaves of a bound propagation derives from `two_vars[idx]` and a
    /// bound whose leaves are `other`: both lists, concatenated. `None` when
    /// either is unknown — the bound then has no provenance — and past
    /// [`MAX_LEAVES`], so a long propagation chain cannot make every derived
    /// bound carry (and copy) an ever longer list.
    fn derived_why(&self, idx: usize, other: Option<&Why>) -> Option<Why> {
        let mut leaves = self.tv_leaves(idx)?;
        leaves.extend(other?.iter().cloned());
        (leaves.len() <= MAX_LEAVES).then(|| std::sync::Arc::from(leaves))
    }

    /// A Farkas witness that adds `leaves` with multiplier 1 each, with
    /// provenance; `None` when a number does not fit the witness's `i64` or
    /// the sum does not refute (see [`witness_refutes`]).
    fn leaves_witness(&self, leaves: &[Leaf]) -> Option<LinArithWitness> {
        let mut bounds = Vec::with_capacity(leaves.len());
        let mut sources = Vec::with_capacity(leaves.len());
        for l in leaves {
            let mut coeffs: Vec<(String, i64)> = Vec::with_capacity(l.coeffs.len());
            for (n, c) in &l.coeffs {
                if *c == 0 {
                    continue;
                }
                // `x + sign·y` with `x == y` is one variable.
                match coeffs.iter_mut().find(|(m, _)| m == n) {
                    Some((_, e)) => *e = e.checked_add(i64::try_from(*c).ok()?)?,
                    None => coeffs.push((n.clone(), i64::try_from(*c).ok()?)),
                }
            }
            coeffs.retain(|(_, c)| *c != 0);
            let op = match l.op {
                "<=" => BoundOp::Le,
                "<" => BoundOp::Lt,
                ">=" => BoundOp::Ge,
                ">" => BoundOp::Gt,
                _ => return None,
            };
            bounds.push(LinearBound { coeffs, op, rhs: i64::try_from(l.k).ok()? });
            sources.push(l.src.clone());
        }
        let farkas = vec![1; bounds.len()];
        let w = self.with_provenance(LinArithWitness { bounds, farkas, ..Default::default() }, sources);
        witness_refutes(&w).then_some(w)
    }

    /// Attach provenance to a Farkas witness: the term behind each variable
    /// name its bounds use, and the asserted literal behind each bound
    /// (`sources`, same index as `bounds`; `None` for a derived bound).
    ///
    /// With them `adsmt-cert` checks that each bound — possibly tightened to
    /// the integers — follows from a literal the step assumes; without them
    /// it can check only that the bounds contradict EACH OTHER, which is why
    /// such a witness re-checks as unverified. A name this theory cannot map
    /// back to a term (it should not happen: every name is minted from one)
    /// leaves the witness without provenance rather than half of it.
    fn with_provenance(&self, mut w: LinArithWitness, sources: Vec<Option<Src>>) -> LinArithWitness {
        let mut used: Vec<&String> = w.bounds.iter().flat_map(|b| b.coeffs.iter().map(|(n, _)| n)).collect();
        used.sort();
        used.dedup();
        let vars: Option<Vec<(String, Term)>> = used
            .into_iter()
            .map(|n| self.key_terms.get(n).map(|t| (n.clone(), t.clone())))
            .collect();
        if let Some(vars) = vars
            && sources.len() == w.bounds.len()
        {
            w.vars = vars;
            w.sources = sources;
        }
        w
    }

    /// Turn a derived entry's provenance into a Farkas witness.
    ///
    /// The provenance is a multiset of ASSERTED `two_vars` indices, so
    /// an index's multiplicity IS its Farkas multiplier — Fourier–Motzkin
    /// only ever adds constraints with coefficient 1. Each asserted
    /// entry expands from the virtual variable `x + sign·y` back into
    /// per-variable coefficients.
    ///
    /// Returns `None` if the provenance is empty (nothing to attribute)
    /// or a coefficient does not fit the witness's `i64`, so the caller
    /// falls back rather than emitting wrapped numbers.
    fn farkas_from_origin(&self, origin: &[usize]) -> Option<LinArithWitness> {
        use std::collections::BTreeMap;
        if origin.is_empty() {
            return None;
        }
        let mut mult: BTreeMap<usize, i64> = BTreeMap::new();
        for &i in origin {
            *mult.entry(i).or_insert(0) += 1;
        }
        let mut bounds = Vec::with_capacity(mult.len());
        let mut farkas = Vec::with_capacity(mult.len());
        let mut sources = Vec::with_capacity(mult.len());
        for (idx, m) in mult {
            let tv = self.two_vars.get(idx)?;
            let op = match tv.op {
                "<=" => BoundOp::Le,
                "<" => BoundOp::Lt,
                ">=" => BoundOp::Ge,
                ">" => BoundOp::Gt,
                _ => return None,
            };
            let sign = i64::try_from(tv.sign).ok()?;
            let k = i64::try_from(tv.k).ok()?;
            bounds.push(LinearBound {
                coeffs: vec![(tv.x.clone(), 1), (tv.y.clone(), sign)],
                op,
                rhs: k,
            });
            farkas.push(m);
            sources.push(tv.src.clone());
        }
        Some(self.with_provenance(LinArithWitness { bounds, farkas, ..Default::default() }, sources))
    }

    fn fm_cross_eliminate(&mut self) -> Option<TheoryWitness> {
        const MAX_PASSES: usize = 16;
        for _ in 0..MAX_PASSES {
            let before = self.two_vars.len();
            let snapshot = self.two_vars.clone();
            for i in 0..snapshot.len() {
                for j in 0..snapshot.len() {
                    if i == j { continue; }
                    let a = &snapshot[i];
                    let b = &snapshot[j];
                    if !matches!(a.op, "<=" | "<") || !matches!(b.op, "<=" | "<") {
                        continue;
                    }
                    // Cancellation requires a's y-coefficient and b's
                    // x-coefficient (always 1) to sum to 0; with our
                    // shape this means a.sign == -1 AND a.y == b.x.
                    if a.sign != -1 { continue; }
                    if a.y != b.x { continue; }
                    let new_x = a.x.clone();
                    let new_y = b.y.clone();
                    let new_sign = b.sign;
                    // The sum of two asserted constants can leave `i128`; a
                    // wrapped `k` is a bound nobody asserted. Skip the
                    // derivation and arm the backstop instead.
                    let Some(new_k) = a.k.checked_add(b.k) else {
                        self.note_overflow("Fourier–Motzkin");
                        continue;
                    };
                    let new_op = if a.op == "<" || b.op == "<" { "<" } else { "<=" };
                    // Tightness: skip unless strictly tighter than
                    // any existing entry for the same shape. For `<=`
                    // / `<`, "tighter" means smaller `k`; for strict
                    // vs non-strict at the same `k`, `<` is tighter.
                    let redundant = self.two_vars.iter().any(|t| {
                        t.x == new_x && t.y == new_y && t.sign == new_sign
                            && existing_dominates(t.op, t.k, new_op, new_k)
                    });
                    if redundant { continue; }
                    // FM adds `a` and `b` with multipliers [1, 1], so the
                    // combined provenance is their concatenation.
                    let mut origin: Vec<usize> =
                        Vec::with_capacity(a.origin.len() + b.origin.len());
                    origin.extend_from_slice(&a.origin);
                    origin.extend_from_slice(&b.origin);
                    let entry = TwoVar {
                        x: new_x.clone(),
                        y: new_y.clone(),
                        sign: new_sign,
                        op: new_op,
                        k: new_k,
                        origin: std::sync::Arc::from(origin),
                        src: None,
                    };
                    // Eager conflict on self-loop infeasibility.
                    if entry.x == entry.y && 1 + entry.sign == 0
                        && self_loop_infeasible(entry.op, entry.k)
                    {
                        if let Some(w) = self.farkas_from_origin(&entry.origin) {
                            return Some(TheoryWitness::LinArith(w));
                        }
                        return Some(TheoryWitness::Opaque {
                            kind: self.name_.into(),
                            notes: format!(
                                "FM chain conflict: derived `0 {} {}` from cycle through {} \
(no structural witness: provenance unavailable or a coefficient exceeds i64)",
                                entry.op, entry.k, entry.x
                            ),
                        });
                    }
                    self.two_vars.push(entry);
                }
            }
            if self.two_vars.len() == before {
                break;
            }
        }
        // Post-closure scan for self-loops we may have already had on
        // entry (rare, but covers ¬-driven negative-polarity asserts).
        for tv in &self.two_vars {
            if tv.x == tv.y && 1 + tv.sign == 0 && self_loop_infeasible(tv.op, tv.k) {
                if let Some(w) = self.farkas_from_origin(&tv.origin) {
                    return Some(TheoryWitness::LinArith(w));
                }
                return Some(TheoryWitness::Opaque {
                    kind: self.name_.into(),
                    notes: format!(
                        "FM chain conflict: derived `0 {} {}` from cycle through {} \
(no structural witness: provenance unavailable or a coefficient exceeds i64)",
                        tv.op, tv.k, tv.x
                    ),
                });
            }
        }
        None
    }

    /// Does the pool hold a pair of `≤`/`<` entries that COULD cancel a shared
    /// variable, but which [`Self::fm_cross_eliminate`] never attempts?
    ///
    /// The elimination fires only for `a.sign == -1 && a.y == b.x` — a
    /// POSITIONAL test, while `norm_two_var` does not sort a pair by name. So a
    /// chain whose shared variable lands in the `y` slot of both entries is
    /// silently skipped, and a `Sat` resting on the resulting non-closure is
    /// wrong. Two measured cases, both `unsat` under z3 AND cvc5 (#65):
    /// `x+y ≤ 0, z−y ≤ 0, x+z ≥ 1` and `x = y, x+y ≤ 1, x+y ≥ 1`.
    ///
    /// This detects the miss rather than guessing at it, which matters: the
    /// blunter test "any `sign == +1` entry" also withholds `Sat` from
    /// `x ≥ 0, y ≥ 0, x+y ≤ 10`, which the pool decides correctly and which
    /// `fourier_motzkin_two_var_consistent_is_sat` pins.
    ///
    /// In an entry `x + sign·y ≤ k`, a variable's coefficient is `+1` in the
    /// `x` slot and `sign` in the `y` slot; two entries can be added to cancel
    /// `v` exactly when its coefficients sum to zero. Self-pairs (`x == y`) are
    /// skipped — their coefficient is not slot-determined, and the `sign == -1`
    /// case is the harmless `0 ≤ k` shape `self_loop_infeasible` owns.
    fn has_unattempted_chain(&self) -> bool {
        let le: Vec<&TwoVar> = self
            .two_vars
            .iter()
            .filter(|t| matches!(t.op, "<=" | "<") && t.x != t.y)
            .collect();
        let coeff = |t: &TwoVar, v: &str| -> Option<i128> {
            if t.x == v {
                Some(1)
            } else if t.y == v {
                Some(t.sign)
            } else {
                None
            }
        };
        for a in &le {
            for b in &le {
                if std::ptr::eq(*a, *b) {
                    continue;
                }
                let attempted = (a.sign == -1 && a.y == b.x) || (b.sign == -1 && b.y == a.x);
                if attempted {
                    continue;
                }
                for v in [a.x.as_str(), a.y.as_str()] {
                    if let (Some(ca), Some(cb)) = (coeff(a, v), coeff(b, v))
                        && ca + cb == 0
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Direct same-pair feasibility over the two-variable pool.
    ///
    /// Each `TwoVar` constrains the "virtual variable" `v = x + sign·y`.
    /// `fm_cross_eliminate` only chains `≤`/`<` constraints (to cancel a
    /// shared middle variable), so a direct clash between a `≤`/`<` and a
    /// `≥`/`>` on the SAME `(x, y, sign)` pair was never tested — e.g. an
    /// EUF-shared equality `x = y` (recorded as `x−y ≤ 0 ∧ x−y ≥ 0`)
    /// against a comparison `x > y` (`x−y > 0`). Group every entry by its
    /// pair, intersect the implied lower/upper bounds (the same interval
    /// arithmetic `record_bound` uses for single variables, with the same
    /// LIA strict→next-integer tightening), and flag an empty interval.
    /// **Sound**: every grouped constraint genuinely bounds the same
    /// linear term, so an empty intersection is a real conflict.
    fn two_var_same_pair_conflict(&self) -> Option<TheoryWitness> {
        for ((x, y, sign), (lower, upper, lower_at, upper_at)) in &self.pair_bound_groups() {
            if let (Some((lo, lstrict)), Some((up, ustrict))) = (lower, upper)
                && (lo > up || (lo == up && (*lstrict || *ustrict)))
            {
                // The virtual variable is `x + sign·y`, so expanding it
                // back into per-variable coefficients turns the two
                // bounds into an ordinary Farkas pair with multipliers
                // [1, 1] — the same shape as the single-variable case,
                // just over two columns.
                let fits = |v: i128| i64::try_from(v).ok();
                // Preferred: the combination of the asserted entries the two
                // group bounds come from, each citing its literal.
                if let (Some(li), Some(ui)) = (lower_at, upper_at)
                    && let (Some(mut a), Some(b)) = (self.tv_leaves(*li), self.tv_leaves(*ui))
                {
                    a.extend(b);
                    if let Some(w) = self.leaves_witness(&a) {
                        return Some(TheoryWitness::LinArith(w));
                    }
                }
                if let (Some(lo64), Some(up64), Some(sg)) =
                    (fits(*lo), fits(*up), fits(*sign))
                {
                    let coeffs = vec![(x.clone(), 1i64), (y.clone(), sg)];
                    let w = LinArithWitness {
                        bounds: vec![
                            LinearBound {
                                coeffs: coeffs.clone(),
                                op: if *lstrict { BoundOp::Gt } else { BoundOp::Ge },
                                rhs: lo64,
                            },
                            LinearBound {
                                coeffs,
                                op: if *ustrict { BoundOp::Lt } else { BoundOp::Le },
                                rhs: up64,
                            },
                        ],
                        farkas: vec![1, 1],
                        ..Default::default()
                    };
                    // Without provenance: re-summed, but unverified.
                    return Some(TheoryWitness::LinArith(w));
                }
                let pair = if *sign < 0 { format!("{x} - {y}") } else { format!("{x} + {y}") };
                return Some(TheoryWitness::Opaque {
                    kind: self.name_.into(),
                    notes: format!(
                        "two-var bounds infeasible on ({pair}): lower ({lo}, strict={lstrict}) \
vs upper ({up}, strict={ustrict}) (no structural witness: a coefficient exceeds i64)"
                    ),
                });
            }
        }
        None
    }

    /// Intersect every two-var constraint into per-pair `(lower, upper)` bounds
    /// on the canonical virtual variable `kx + sign·ky` (operands ordered so
    /// mirror constraints — `x−y` and `y−x` — land in one group). Shared by
    /// [`Self::two_var_same_pair_conflict`] (empty-interval check) and
    /// [`Self::var_diseq_conflict`] (pinned-equality vs `≠` check).
    #[allow(clippy::type_complexity)]
    fn pair_bound_groups(
        &self,
    ) -> HashMap<(String, String, i128), PairBounds> {
        let is_lia = self.name_ == "LIA";
        let mut groups: HashMap<(String, String, i128), PairBounds> = HashMap::new();
        for (idx, tv) in self.two_vars.iter().enumerate() {
            let (kx, ky, op, k) = if tv.sign == -1 && tv.x > tv.y {
                let flipped = match tv.op {
                    "<=" => ">=", "<" => ">", ">=" => "<=", ">" => "<", o => o,
                };
                // `-i128::MIN` does not exist. Such an entry cannot join a
                // group; it was already flagged incomplete when pushed
                // (`push_asserted_two_var`), so dropping it here loses a
                // conflict at most — never fabricates one.
                let Some(nk) = tv.k.checked_neg() else { continue };
                (tv.y.clone(), tv.x.clone(), flipped, nk)
            } else if tv.sign == 1 && tv.x > tv.y {
                (tv.y.clone(), tv.x.clone(), tv.op, tv.k)
            } else {
                (tv.x.clone(), tv.y.clone(), tv.op, tv.k)
            };
            let (lower, upper, lower_at, upper_at) = groups.entry((kx, ky, tv.sign)).or_default();
            let at = Some(idx);
            match op {
                "<=" => merge_upper(upper, upper_at, (k, false), at),
                "<" => merge_upper(upper, upper_at, strict_upper(is_lia, k), at),
                ">=" => merge_lower(lower, lower_at, (k, false), at),
                ">" => merge_lower(lower, lower_at, strict_lower(is_lia, k), at),
                _ => {}
            }
        }
        groups
    }

    /// A variable-variable disequality `x ≠ y` conflicts when the two-var
    /// closure pins the pair to equality. After FM closure, the canonical group
    /// `(x, y, −1)` for `x − y` is pinned to a single value `v` iff its lower
    /// and upper bounds coincide non-strictly; `x = y` is exactly `v = 0`, which
    /// `x ≠ y` contradicts (antisymmetry: `x ≤ y ∧ y ≤ x ∧ x ≠ y`).
    ///
    /// **Sound**: the pin is entailed by the asserted bounds (an empty-or-point
    /// interval is a genuine consequence), and `x − y = 0 ∧ x ≠ y` is a real
    /// contradiction. **Inert on reals where it should be**: a real pair pinned
    /// to a nonzero value, or not pinned at all, never fires.
    fn var_diseq_conflict(&self) -> Option<TheoryWitness> {
        if self.var_diseqs.is_empty() {
            return None;
        }
        let groups = self.pair_bound_groups();
        for (x, y) in &self.var_diseqs {
            // `var_diseqs` are stored canonical (x < y), matching the group key
            // for the `x − y` virtual variable (sign = −1).
            if let Some((Some((lo, false)), Some((up, false)), _, _)) = groups.get(&(x.clone(), y.clone(), -1))
                && lo == up
                && *lo == 0
            {
                return Some(TheoryWitness::Opaque {
                    kind: self.name_.into(),
                    notes: format!("two-var bounds pin {x} = {y}, contradicting the disequality {x} ≠ {y}"),
                });
            }
        }
        None
    }

    /// Singleton-bound vs disequality: an asserted `v ≠ k` conflicts
    /// with bounds that pin `v` to the single value `k`. The bounds must
    /// be a **closed, non-strict, equal** pair `[k, k]` — over LIA this
    /// is exactly what the strict→next-integer tightening produces for a
    /// constrained interval like `0 < v < 2` (⟹ `v ∈ [1,1]`), so the
    /// **integrality** (the `IntegerLike(Int)` instance) is what makes
    /// the rule bite. **Sound + inert on reals**: `record_bound` under
    /// LRA keeps strict inequalities strict (`0<v<2` ⟹ lower `(0,true)`,
    /// upper `(2,true)` — never a non-strict singleton), so the rule
    /// never fires on a real carrier where `0<v<2 ∧ v≠1` IS sat. The
    /// emitted conflict is genuine: `v ∈ [k,k]` entails `v = k`, which
    /// the asserted `v ≠ k` directly contradicts (we only ADD an
    /// entailed equality, never drop a constraint).
    fn singleton_diseq_conflict(&self) -> Option<TheoryWitness> {
        for (v, k) in &self.diseqs {
            if let (Some((lo, false)), Some((up, false))) = self.tight_bounds_strict(v)
                && lo == up
                && lo == *k
            {
                return Some(TheoryWitness::Opaque {
                    kind: self.name_.into(),
                    notes: format!(
                        "singleton bound {v} ∈ [{k},{k}] contradicts the disequality {v} ≠ {k}"
                    ),
                });
            }
        }
        None
    }

    /// Decompose `t` as `var + k` where `var` is a variable and `k` a
    /// (possibly negative) integer constant — accepting `(+ var lit)`,
    /// `(+ lit var)`, and `(- var lit)`. Returns `(var_name, k)`.
    /// `(- lit var)` (coefficient −1 on the variable) is NOT this shape
    /// and returns `None`.
    fn dest_var_offset(t: &Term) -> Option<(String, i128)> {
        let TermInner::App(outer, rhs) = t.kind() else { return None };
        let TermInner::App(head, lhs) = outer.kind() else { return None };
        let TermInner::Const(c) = head.kind() else { return None };
        match c.name.as_str() {
            "+" => {
                if let (TermInner::Var(v), Some(k)) = (lhs.kind(), Self::int_lit(rhs)) {
                    return Some((v.name.clone(), k));
                }
                if let (Some(k), TermInner::Var(v)) = (Self::int_lit(lhs), rhs.kind()) {
                    return Some((v.name.clone(), k));
                }
                None
            }
            "-" => {
                if let (TermInner::Var(v), Some(k)) = (lhs.kind(), Self::int_lit(rhs)) {
                    Some((v.name.clone(), -k))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Recognise `(<= x k)` / `(< x k)` / `(>= x k)` / `(> x k)`
    /// where `x` is a variable and `k` an integer literal.
    /// The canonical arithmetic variable name for `t`, minting a Nelson-Oppen
    /// interface variable when `t` is an Int/Real-sorted term the linear parser
    /// cannot decompose. Returns `None` for a term of any other sort (that
    /// literal belongs to another theory) and for an integer literal (which is
    /// a constant, not a variable — interning one as a variable would let the
    /// bound store pick a value for the numeral `5`).
    ///
    /// See [`iface_names`](Self::iface_names) for why this is sound and where
    /// it is deliberately incomplete.
    fn iface_name(&mut self, t: &Term) -> Option<String> {
        if let TermInner::Var(v) = t.kind() {
            return Some(v.name.clone());
        }
        if Self::int_lit(t).is_some() {
            return None;
        }
        let ty = t.type_of().to_string();
        if ty != "Int" && ty != "Real" {
            return None;
        }
        // A term the linear parser CAN decompose must never become an interface
        // variable. `(x + y + z)` linearizes to three variables; interning it
        // whole would sever it from every other atom mentioning `x`, `y` or `z`
        // and silently REPLACE the multi-variable incompleteness backstop with a
        // wrong answer. (Caught by `multivar_comparison_drops_to_unknown`, which
        // is exactly what that test is for.) Only a genuinely foreign
        // shape — a UF application, a selector, a non-linear product — gets a
        // name here.
        if Self::linearize(t).is_some() {
            return None;
        }
        if let Some(n) = self.iface_names.get(t) {
            return Some(n.clone());
        }
        // `!if.N` is in the reserved generated namespace (`adsmt_names`): every
        // face escapes a user name that starts with `!`. (It was `%if#N%`,
        // which a Verus-style `%` identifier could spell.)
        let name = adsmt_names::fresh("if", self.iface_names.len());
        self.iface_names.insert(t.clone(), name.clone());
        self.key_terms.insert(name.clone(), t.clone());
        Some(name)
    }

    /// [`parse_comparison`](Self::parse_comparison) widened to accept ANY
    /// Int/Real-sorted operand on the variable side, via
    /// [`iface_name`](Self::iface_name). Handles both orientations
    /// (`t op k` and `k op t`, the latter with the operator flipped).
    fn parse_comparison_iface(&mut self, t: &Term) -> Option<(String, &'static str, i128)> {
        let TermInner::App(outer, rhs) = t.kind() else { return None };
        let TermInner::App(head, lhs) = outer.kind() else { return None };
        let TermInner::Const(c) = head.kind() else { return None };
        let op = match c.name.as_str() {
            "<=" | "le" => "<=",
            "<" | "lt" => "<",
            ">=" | "ge" => ">=",
            ">" | "gt" => ">",
            _ => return None,
        };
        if let Some(k) = Self::int_lit(rhs)
            && let Some(v) = self.iface_name(lhs)
        {
            return Some((v, op, k));
        }
        // `k op t` — the same bound on `t` with the operator mirrored.
        if let Some(k) = Self::int_lit(lhs)
            && let Some(v) = self.iface_name(rhs)
        {
            let flipped = match op {
                "<=" => ">=",
                "<" => ">",
                ">=" => "<=",
                ">" => "<",
                _ => return None,
            };
            return Some((v, flipped, k));
        }
        None
    }

    fn parse_comparison(t: &Term) -> Option<(String, &'static str, i128)> {
        if let TermInner::App(outer, rhs) = t.kind()
            && let TermInner::App(head, lhs) = outer.kind()
            && let TermInner::Const(c) = head.kind()
        {
            let op = match c.name.as_str() {
                "<=" | "le" => "<=",
                "<"  | "lt" => "<",
                ">=" | "ge" => ">=",
                ">"  | "gt" => ">",
                _ => return None,
            };
            if let TermInner::Var(v) = lhs.kind()
                && let Some(k) = Self::int_lit(rhs)
            {
                return Some((v.name.clone(), op, k));
            }
        }
        None
    }

    /// Integer literal: `Const` named `int:<n>`, or the bare numeric
    /// form `<n>` as a constant name.
    fn int_lit(t: &Term) -> Option<i128> {
        if let TermInner::Const(c) = t.kind() {
            if let Some(rest) = c.name.strip_prefix("int:") {
                return rest.parse::<i128>().ok();
            }
            return c.name.parse::<i128>().ok();
        }
        None
    }

    /// Parse `t` into a linear combination `Σ cᵢ·xᵢ + c` — the coefficient map
    /// (by variable NAME) plus the constant. Handles `+`, `-` (binary; unary
    /// `-x` reaches as `(- 0 x)` from the parser), `*` by a constant factor, bare
    /// variables, and integer literals. `None` for any non-linear shape (a
    /// variable·variable `*`, `div`/`mod`, a function application) or an `i128`
    /// overflow — the caller then stays conservative. Used by the #348 compound
    /// linear-equality normalization (the simple `(var,lit)`/`(var,var±k)` shapes
    /// are claimed earlier; a compound equality with variable cancellation such
    /// as `(= 4 (- j j))` used to fall through to UF and merge opaquely).
    pub fn linearize(t: &Term) -> Option<(BTreeMap<String, i128>, i128)> {
        Self::linearize_status(t).ok().flatten()
    }

    /// [`linearize`](Self::linearize), but telling OVERFLOW apart from
    /// "not linear".
    ///
    /// The two are not the same thing to a caller that is about to drop an
    /// atom. "Not linear" means another theory owns it (`(f x) = 5` is UF's,
    /// and congruence can match a constant) — dropping it here is safe. An
    /// overflow means the atom IS ours and we could not represent it, and
    /// dropping it without arming the backstop is a false `sat` waiting to
    /// happen. Measured: `(= MAX (* 2 MIN))` — the product leaves `i128`,
    /// `linearize` said `None`, the atom fell to UF as two unrelated
    /// constants, and the engine answered `sat` to an unsatisfiable formula.
    ///
    /// `Ok(None)` = not linear; `Err(())` = linear shape, constant overflow.
    #[allow(clippy::result_unit_err)]
    pub fn linearize_status(t: &Term) -> Result<Option<(BTreeMap<String, i128>, i128)>, ()> {
        if let Some(k) = Self::int_lit(t) {
            return Ok(Some((BTreeMap::new(), k)));
        }
        if let TermInner::Var(v) = t.kind() {
            let mut m = BTreeMap::new();
            m.insert(v.name.clone(), 1);
            return Ok(Some((m, 0)));
        }
        // `abs` is UNARY, so it is one `App` deep — peeled before the binary
        // destructuring below. Ground only, same reason as `div`/`mod`.
        if let TermInner::App(h, x) = t.kind()
            && let TermInner::Const(hc) = h.kind()
            && hc.name == "abs"
            && let Some((m, k)) = Self::linearize_status(x)?
            && m.is_empty()
        {
            return Ok(Some((BTreeMap::new(), k.checked_abs().ok_or(())?)));
        }
        let TermInner::App(outer, b) = t.kind() else { return Ok(None) };
        let TermInner::App(head, a) = outer.kind() else { return Ok(None) };
        let TermInner::Const(c) = head.kind() else { return Ok(None) };
        match c.name.as_str() {
            "+" | "-" => {
                let Some((mut ma, ca)) = Self::linearize_status(a)? else { return Ok(None) };
                let Some((mb, cb)) = Self::linearize_status(b)? else { return Ok(None) };
                let neg = c.name == "-";
                for (k, v) in mb {
                    let e = ma.entry(k).or_insert(0);
                    *e = if neg { e.checked_sub(v).ok_or(())? } else { e.checked_add(v).ok_or(())? };
                }
                let cc = if neg { ca.checked_sub(cb).ok_or(())? } else { ca.checked_add(cb).ok_or(())? };
                Ok(Some((ma, cc)))
            }
            // SMT-LIB's Euclidean `div`/`mod`, folded when BOTH operands are
            // ground. The engine had no rule for these at all, so a goal as
            // plain as `div(7, 2) = 3` was a dropped atom answered `sat`.
            // Division by zero is left unspecified by SMT-LIB, so it is not
            // folded — it falls through and the drop arms the backstop.
            "div" | "mod" => {
                let Some((ma, ca)) = Self::linearize_status(a)? else { return Ok(None) };
                let Some((mb, cb)) = Self::linearize_status(b)? else { return Ok(None) };
                if !ma.is_empty() || !mb.is_empty() || cb == 0 {
                    return Ok(None);
                }
                let v = if c.name == "div" {
                    ca.checked_div_euclid(cb).ok_or(())?
                } else {
                    ca.checked_rem_euclid(cb).ok_or(())?
                };
                Ok(Some((BTreeMap::new(), v)))
            }
            "*" => {
                // Linear only when at least one factor is a pure constant.
                let Some(la) = Self::linearize_status(a)? else { return Ok(None) };
                let Some(lb) = Self::linearize_status(b)? else { return Ok(None) };
                let (coeffs, c0, s) = if la.0.is_empty() {
                    (lb.0, lb.1, la.1)
                } else if lb.0.is_empty() {
                    (la.0, la.1, lb.1)
                } else {
                    return Ok(None);
                };
                let mut m = BTreeMap::new();
                for (k, v) in coeffs {
                    m.insert(k, v.checked_mul(s).ok_or(())?);
                }
                Ok(Some((m, c0.checked_mul(s).ok_or(())?)))
            }
            _ => Ok(None),
        }
    }

    /// Did this (in)equality overflow anywhere on OUR side of the fence —
    /// linearising either operand, or forming the difference `a − b` that
    /// every reduction here starts from?
    ///
    /// The difference matters: `(= 1 MIN)` linearises both sides fine and
    /// overflows only in `1 − MIN`. Measured as a false `sat` when only the
    /// operands were checked.
    fn operand_overflow(t: &Term) -> bool {
        let TermInner::App(outer, b) = t.kind() else { return false };
        let TermInner::App(_, a) = outer.kind() else { return false };
        match (Self::linearize_status(a), Self::linearize_status(b)) {
            (Err(()), _) | (_, Err(())) => true,
            (Ok(Some((ma, ca))), Ok(Some((mb, cb)))) => {
                ca.checked_sub(cb).is_none()
                    || mb.iter().any(|(k, v)| ma.get(k).copied().unwrap_or(0).checked_sub(*v).is_none())
            }
            _ => false,
        }
    }

    /// General linear-comparison reduction — the inequality counterpart of
    /// #348's equality reduction, and the same idea: stop matching SHAPES and
    /// reduce to the normal form.
    ///
    /// The parsers above match shapes (`x op k`, `x + sign·y op k`). An atom
    /// that says the same thing in a shape none of them names falls past all
    /// of them and is dropped. Measured on the SMT-LIB path, that included
    /// every *variable-free* comparison — `1 > 0`, `2 > 1`, `0 >= 0` all came
    /// back `unknown` — and `n + 1 > n`, where the variables cancel and only
    /// `1 > 0` is left. (`n >= n` closed, because it happens to hit the
    /// self-loop case.) Those are the shapes one would otherwise be tempted to
    /// hard-code as a table of known tautologies; the normal form derives them
    /// instead, so `n + 2 > n + 1` needs no entry of its own.
    ///
    /// Reduce `a − b` to `Σ cᵢ·xᵢ + c`, so the atom means `Σ cᵢ·xᵢ + c op 0`:
    ///
    /// - **0 variables** → `c op 0` is a closed question: decide it.
    /// - **1 variable** → `c₁·x op −c`, a bound on `x`. The division must
    ///   round the way that keeps the bound IMPLIED: under LIA `2x < 3` is
    ///   `x ≤ 1`, and under LRA a non-divisible bound is not representable in
    ///   the `i128` store at all — `x ≤ 1.5` is *not* `x ≤ 1`, and recording
    ///   the tighter one would fabricate conflicts — so it is dropped with the
    ///   incompleteness backstop armed.
    /// - **≥2 variables** → left to the two-var pool exactly as before.
    ///
    /// Returns `None` when this does not claim the atom, so every caller keeps
    /// its previous behaviour untouched; it runs only where the shape parsers
    /// have already declined.
    fn assert_general_comparison(&mut self, lit: &Literal) -> Option<AssertResult> {
        let (op, a, b) = dest_comparison(&lit.term)?;
        let op = if lit.polarity { op } else { negate_cmp(op)? };
        let (ma, ca) = Self::linearize(&a)?;
        let (mb, cb) = Self::linearize(&b)?;
        let c = ca.checked_sub(cb)?;
        let mut diff = ma;
        for (k, v) in mb {
            let e = diff.entry(k).or_insert(0);
            *e = e.checked_sub(v)?;
        }
        diff.retain(|_, v| *v != 0);
        match diff.len() {
            0 => {
                let holds = match op {
                    "<=" => c <= 0,
                    "<" => c < 0,
                    ">=" => c >= 0,
                    ">" => c > 0,
                    _ => return None,
                };
                if holds {
                    // A ground tautology constrains nothing, but it IS fully
                    // captured — `Accepted`, not `Ignored`.
                    return Some(AssertResult::Accepted);
                }
                // `c op 0` is false, so the atom alone is the contradiction.
                // Spell it as the one-element Farkas combination it is —
                // `Σ (nothing) op −c` with multiplier 1 — rather than an
                // opaque note, so `Certificate::recheck` can replay it.
                let witness = match i64::try_from(-c) {
                    Ok(rhs) => TheoryWitness::LinArith(self.with_provenance(
                        LinArithWitness {
                            bounds: vec![LinearBound {
                                coeffs: Vec::new(),
                                op: match op {
                                    "<=" => BoundOp::Le,
                                    "<" => BoundOp::Lt,
                                    ">=" => BoundOp::Ge,
                                    ">" => BoundOp::Gt,
                                    _ => return None,
                                },
                                rhs,
                            }],
                            farkas: vec![1],
                            ..Default::default()
                        },
                        vec![Some((lit.term.clone(), lit.polarity))],
                    )),
                    // Outside `i64` the witness would carry wrapped numbers.
                    Err(_) => TheoryWitness::Opaque {
                        kind: self.name_.into(),
                        notes: format!(
                            "linear comparison reduces to the false ground bound {c} {op} 0"
                        ),
                    },
                };
                self.conflict = Some(witness.clone());
                Some(AssertResult::Conflict { witness })
            }
            1 => {
                let (var, &coeff) = diff.iter().next().expect("len == 1");
                let var = var.clone();
                // `coeff·x + c op 0`  ⇒  `coeff·x op −c`, then divide by
                // `coeff` — flipping the relation when it is negative.
                let m = c.checked_neg()?;
                let (op, d, m) = if coeff < 0 {
                    (flip_cmp(op)?, coeff.checked_neg()?, m.checked_neg()?)
                } else {
                    (op, coeff, m)
                };
                let (rec_op, rec_k) = if self.name_ == "LIA" {
                    match op {
                        "<=" => ("<=", floor_div(m, d)?),
                        "<" => ("<=", ceil_div(m, d)?.checked_sub(1)?),
                        ">=" => (">=", ceil_div(m, d)?),
                        ">" => (">=", floor_div(m, d)?.checked_add(1)?),
                        _ => return None,
                    }
                } else if m % d == 0 {
                    (op, m / d)
                } else {
                    // LRA, fractional: see the doc comment. Dropping it is
                    // sound only with the backstop armed.
                    self.note_incomplete(|| {
                        format!("LRA {d}·{var} {op} {m}: fractional bound not representable")
                    });
                    return Some(AssertResult::Ignored);
                };
                if let Some(w) = self.record_bound(var, rec_op, rec_k) {
                    self.conflict = Some(w.clone());
                    return Some(AssertResult::Conflict { witness: w });
                }
                Some(AssertResult::Accepted)
            }
            _ => None,
        }
    }

    /// Combine an incoming bound with the existing one for `var`.
    /// Returns Some(conflict_witness) if the combined bounds become
    /// infeasible.
    fn record_bound(&mut self, var: String, op: &str, k: i128) -> Option<TheoryWitness> {
        let src = self.cur_src.clone();
        let derived = self.pending_why.take();
        // The leaves of the bound recorded here: the propagation's, when it
        // derived the bound; otherwise the bound itself, in the form stored
        // (tightened under LIA), citing the literal being asserted.
        let why = |stored: BoundValue, lower: bool| -> Option<Why> {
            if let Some(w) = &derived {
                return Some(w.clone());
            }
            let op = match (lower, stored.1) {
                (true, false) => ">=",
                (true, true) => ">",
                (false, false) => "<=",
                (false, true) => "<",
            };
            Some(std::sync::Arc::from(vec![Leaf { coeffs: vec![(var.clone(), 1)], op, k: stored.0, src: src.clone() }]))
        };
        let b = self.bounds.entry(var.clone()).or_default();
        // LIA-specific tightening: integer semantics convert strict
        // inequalities to non-strict on the next integer. `x > k`
        // ⇔ `x >= k+1`; `x < k` ⇔ `x <= k-1`. Discovered by the
        // compat audit against oxiz-math's Simplex (v0.13).
        let is_lia = self.name_ == "LIA";
        match op {
            "<=" => merge_upper(&mut b.upper, &mut b.upper_why, (k, false), why((k, false), false)),
            "<" => {
                let new = strict_upper(is_lia, k);
                merge_upper(&mut b.upper, &mut b.upper_why, new, why(new, false));
            }
            ">=" => merge_lower(&mut b.lower, &mut b.lower_why, (k, false), why((k, false), true)),
            ">" => {
                let new = strict_lower(is_lia, k);
                merge_lower(&mut b.lower, &mut b.lower_why, new, why(new, true));
            }
            _ => {}
        }
        // Check feasibility.
        if let (Some((lo, lstrict)), Some((up, ustrict))) = (b.lower, b.upper) {
            let infeasible = lo > up
                || (lo == up && (lstrict || ustrict));
            if infeasible {
                // A STRUCTURAL Farkas witness, not a prose note: the two
                // bounds combine with multipliers [1, 1] to `0 ≤ up - lo`
                // (strict if either is), which is false exactly when the
                // bounds are infeasible. A consumer can re-sum it instead
                // of trusting the theory's word — `LinArithWitness` had
                // zero producers before this.
                //
                // `i128` bounds are narrowed to the witness's `i64`; a
                // bound outside that range falls back to the note rather
                // than emitting a combination with wrapped coefficients.
                let fits = |v: i128| i64::try_from(v).ok();
                // Preferred: the combination of the asserted literals the two
                // bounds are the sums of.
                if let (Some(lw), Some(uw)) = (&b.lower_why, &b.upper_why) {
                    let leaves: Vec<Leaf> = lw.iter().chain(uw.iter()).cloned().collect();
                    if let Some(w) = self.leaves_witness(&leaves) {
                        return Some(TheoryWitness::LinArith(w));
                    }
                }
                if let (Some(lo64), Some(up64)) = (fits(lo), fits(up)) {
                    let w = LinArithWitness {
                        bounds: vec![
                            LinearBound {
                                coeffs: vec![(var.clone(), 1)],
                                op: if lstrict { BoundOp::Gt } else { BoundOp::Ge },
                                rhs: lo64,
                            },
                            LinearBound {
                                coeffs: vec![(var.clone(), 1)],
                                op: if ustrict { BoundOp::Lt } else { BoundOp::Le },
                                rhs: up64,
                            },
                        ],
                        farkas: vec![1, 1],
                        ..Default::default()
                    };
                    // Without provenance: re-summed, but unverified.
                    return Some(TheoryWitness::LinArith(w));
                }
                return Some(TheoryWitness::Opaque {
                    kind: self.name_.into(),
                    notes: format!(
                        "bounds infeasible on {var}: lower ({lo}, strict={lstrict}) vs upper \
({up}, strict={ustrict}) (no structural witness: a bound exceeds i64)"
                    ),
                });
            }
        }
        None
    }

    pub(crate) fn try_assert_to_real_comparison(&mut self, lit: &Literal) -> Option<AssertResult> {
        let (raw_op, a, b) = dest_comparison(&lit.term)?;
        let op = if lit.polarity { raw_op } else { negate_cmp(raw_op)? };

        let (var, op, (p, q)) = if let (Some(v), Some(r)) = (dest_to_real(&a), parse_real_lit(&b)) {
            (v, op, r)
        } else if let (Some(r), Some(v)) = (parse_real_lit(&a), dest_to_real(&b)) {
            let flipped = flip_cmp(op)?;
            (v, flipped, r)
        } else {
            return None;
        };

        // `q` is a power of ten from `parse_real_lit`, so it is always > 0 and
        // `div_euclid` is the true floor.
        let floor = p.div_euclid(q);
        let is_int = (p % q) == 0;
        let ceil = if is_int { floor } else { floor.checked_add(1)? };

        // The Galois adjoints: `ι(n) ≤ r ⇔ n ≤ ⌊r⌋` and `r ≤ ι(n) ⇔ ⌈r⌉ ≤ n`.
        //
        // For the STRICT relations at an integral `r` the bound tightens by one,
        // and that ±1 is handed to `record_bound` as strictness rather than
        // computed here: `strict_upper`/`strict_lower` already do exactly that
        // tightening with CHECKED arithmetic, and keep the bound strict at the
        // boundary instead of wrapping. Doing it here was the one place in the
        // transport that still wrapped.
        let (int_op, k) = match op {
            "<=" => ("<=", floor),
            // n < r, n integer: at integral r that is n ≤ r-1, which is what
            // `record_bound` derives from a STRICT `<` at r under LIA. At a
            // fractional r, `n < r ⟺ n ≤ ⌊r⌋`.
            "<" => {
                if is_int {
                    ("<", floor)
                } else {
                    ("<=", floor)
                }
            }
            ">=" => (">=", ceil),
            ">" => {
                if is_int {
                    (">", ceil)
                } else {
                    (">=", ceil)
                }
            }
            _ => return None,
        };

        if let Some(w) = self.record_bound(var, int_op, k) {
            self.conflict = Some(w.clone());
            Some(AssertResult::Conflict { witness: w })
        } else {
            Some(AssertResult::Accepted)
        }
    }

    pub(crate) fn try_assert_to_real_eq(&mut self, lit: &Literal) -> Option<AssertResult> {
        let (a, b) = lit.term.dest_eq()?;
        let (var, (p, q)) = if let (Some(v), Some(r)) = (dest_to_real(&a), parse_real_lit(&b)) {
            (v, r)
        } else if let (Some(r), Some(v)) = (parse_real_lit(&a), dest_to_real(&b)) {
            (v, r)
        } else {
            return None;
        };
        let is_int = (p % q) == 0;
        if !is_int {
            if lit.polarity {
                let w = TheoryWitness::Opaque {
                    kind: "LIA".into(),
                    notes: format!("integer variable {var} cannot equal non-integer real {p}/{q}"),
                };
                self.conflict = Some(w.clone());
                return Some(AssertResult::Conflict { witness: w });
            } else {
                return Some(AssertResult::Accepted);
            }
        }
        let k = p / q;
        if lit.polarity {
            for op in ["<=", ">="] {
                if let Some(w) = self.record_bound(var.clone(), op, k) {
                    self.conflict = Some(w.clone());
                    return Some(AssertResult::Conflict { witness: w });
                }
            }
            Some(AssertResult::Accepted)
        } else {
            self.diseqs.push((var, k));
            Some(AssertResult::Accepted)
        }
    }
}

/// Rewrite a linear-arithmetic term into a canonical `Σ cᵢ·xᵢ + c` shape.
///
/// # Why this exists
///
/// A *disequality* `¬(a = b)` is a disjunction of strict bounds that a single
/// bound store cannot represent, so [`LinArith::assert`] leaves it `Ignored`
/// and UF's disequality reasoning takes it (see the comment there). UF compares
/// terms STRUCTURALLY — and `n + 0` is not structurally `n`. So nobody knew
/// that `n + 0 = n`, and its negation looked satisfiable: measured, a bare
/// `goal: n + 0 = n` with no hypotheses came back **`sat`**, as did
/// `n - n = 0`, `0 + n = n` and `n * 1 = n`. `n = n` and `n + 1 = n + 1` were
/// fine, which is the tell: both sides were already syntactically equal.
///
/// Canonicalising closes that gap at the source. Once `n + 0` and `n` intern
/// to the SAME hash-consed term, UF sees one term and the disequality is an
/// immediate conflict — no new reasoning, just a shape both theories agree on.
///
/// This is the identity-table idea done as a normal form rather than a pattern
/// list: `x+0`, `0+x`, `x*1`, `x-x` and any nesting of them fall out of one
/// rule instead of needing an entry each.
///
/// Returns `None` for anything not linear (variable·variable, `div`/`mod`, a
/// function application, an `i128` overflow) — the caller then leaves the term
/// exactly as it was, so a shape this does not understand is never altered.
pub fn canonical_linear(t: &Term) -> Option<Term> {
    let (coeffs, konst) = LinArith::linearize(t)?;
    let ty = t.type_of();
    // Rebuild in a fixed order: `BTreeMap` gives the variables by name, and the
    // constant goes last. Two terms with the same linear form therefore rebuild
    // to the identical tree, which is what makes hash-consing collapse them.
    let mut out: Option<Term> = None;
    for (name, c) in coeffs {
        if c == 0 {
            continue;
        }
        let v = Term::var(&name, ty.clone());
        let scaled = if c == 1 {
            v
        } else {
            Term::app(Term::app(int_op("*", &ty), int_num(c, &ty)?).ok()?, v).ok()?
        };
        out = Some(match out {
            None => scaled,
            Some(acc) => Term::app(Term::app(int_op("+", &ty), acc).ok()?, scaled).ok()?,
        });
    }
    Some(match out {
        // A term with no variables is its constant.
        None => int_num(konst, &ty)?,
        Some(acc) if konst == 0 => acc,
        Some(acc) => Term::app(Term::app(int_op("+", &ty), acc).ok()?, int_num(konst, &ty)?).ok()?,
    })
}

/// [`canonical_linear`] for an INTEGER arithmetic term, with every
/// non-arithmetic sub-term treated as an opaque ATOM.
///
/// `canonical_linear` understands variables and literals only, so
/// `f(a) + 0`, `f(a) - f(a)` or `sk(y) + 0` (a Skolem function under a
/// binder) are left alone — and a quantifier instance such as
/// `g(f(c) + 0)`, obtained by instantiating `∀x. g(x + 0) = g(x)` at a
/// universe term `f(c)`, stays structurally distinct from `g(f(c))`. Here
/// any sub-term that is not `+`, `-`, a constant-factor `*`, or a foldable
/// ground `div`/`mod`/`abs` is an atom: an uninterpreted application, a
/// constant, a variable (bound or free — a bound variable is just another
/// atom), a non-linear product, an `ite`. Atoms are first passed through
/// `norm_atom` (the caller normalises INSIDE them), then the sum is rebuilt
/// in a fixed order — variables by name, other atoms by their printed form —
/// so equal linear forms intern to the identical term.
///
/// Only an `Int`-typed term whose head is an arithmetic operator is touched;
/// anything else returns `None`. Every atom must itself be `Int`-typed. Two
/// distinct atoms with the same ordering key, or an `i128` overflow, also
/// give `None`: the caller then falls back, never merges what it cannot tell
/// apart.
///
/// The rewrite is an equality of integer terms (associativity, commutativity,
/// distributivity by constants, `0`/`1` identities, ground folding), so it
/// preserves every model.
pub fn canonical_linear_int_atoms(
    t: &Term,
    norm_atom: &mut dyn FnMut(&Term) -> Term,
) -> Option<Term> {
    let ty = t.type_of();
    if ty != adsmt_core::Type::const_("Int", adsmt_core::Kind::Type) {
        return None;
    }
    if !is_int_arith_head(t) {
        return None;
    }
    let mut atoms: BTreeMap<String, (Term, i128)> = BTreeMap::new();
    let konst = lin_atoms(t, 1, &ty, &mut atoms, norm_atom)?;
    let mut out: Option<Term> = None;
    for (_, (a, c)) in atoms {
        if c == 0 {
            continue;
        }
        let scaled = if c == 1 {
            a
        } else {
            Term::app(Term::app(int_op("*", &ty), int_num(c, &ty)?).ok()?, a).ok()?
        };
        out = Some(match out {
            None => scaled,
            Some(acc) => Term::app(Term::app(int_op("+", &ty), acc).ok()?, scaled).ok()?,
        });
    }
    Some(match out {
        None => int_num(konst, &ty)?,
        Some(acc) if konst == 0 => acc,
        Some(acc) => Term::app(Term::app(int_op("+", &ty), acc).ok()?, int_num(konst, &ty)?).ok()?,
    })
}

/// The coefficient of `atom` in the integer term `t`, read as a linear sum
/// over opaque atoms (the decomposition [`canonical_linear_int_atoms`] uses,
/// atoms taken as they are). `Some(0)` if `atom` is not one of the summands.
/// `None` if `t` is not `Int`, overflows, or `atom` also occurs INSIDE some
/// other atom (then `t` is not linear in it).
pub fn int_linear_coefficient(t: &Term, atom: &Term) -> Option<i128> {
    let ty = t.type_of();
    if ty != adsmt_core::Type::const_("Int", adsmt_core::Kind::Type) {
        return None;
    }
    let mut atoms: BTreeMap<String, (Term, i128)> = BTreeMap::new();
    lin_atoms(t, 1, &ty, &mut atoms, &mut |a: &Term| a.clone())?;
    let mut coeff = 0i128;
    for (a, c) in atoms.values() {
        if a == atom {
            coeff = *c;
        } else if contains_subterm(a, atom) {
            return None;
        }
    }
    Some(coeff)
}

fn contains_subterm(t: &Term, sub: &Term) -> bool {
    if t == sub {
        return true;
    }
    match t.kind() {
        TermInner::App(f, x) => contains_subterm(f, sub) || contains_subterm(x, sub),
        TermInner::Lam(_, b) => contains_subterm(b, sub),
        _ => false,
    }
}

/// Is `t` headed by an operator [`canonical_linear_int_atoms`] interprets?
fn is_int_arith_head(t: &Term) -> bool {
    if let TermInner::App(h, _) = t.kind()
        && let TermInner::Const(c) = h.kind()
        && c.name == "abs"
    {
        return true;
    }
    let TermInner::App(outer, _) = t.kind() else { return false };
    let TermInner::App(head, _) = outer.kind() else { return false };
    let TermInner::Const(c) = head.kind() else { return false };
    matches!(c.name.as_str(), "+" | "-" | "*" | "div" | "mod")
}

/// Accumulate `scale · t` into `atoms`; returns `scale ·` (the constant part).
fn lin_atoms(
    t: &Term,
    scale: i128,
    ty: &adsmt_core::Type,
    atoms: &mut BTreeMap<String, (Term, i128)>,
    norm_atom: &mut dyn FnMut(&Term) -> Term,
) -> Option<i128> {
    if let Some(k) = LinArith::int_lit(t) {
        return k.checked_mul(scale);
    }
    if is_int_arith_head(t) && t.type_of() == *ty {
        // `+` / `-`.
        if let TermInner::App(outer, b) = t.kind()
            && let TermInner::App(head, a) = outer.kind()
            && let TermInner::Const(c) = head.kind()
        {
            match c.name.as_str() {
                "+" | "-" => {
                    let ka = lin_atoms(a, scale, ty, atoms, norm_atom)?;
                    let sb = if c.name == "-" { scale.checked_neg()? } else { scale };
                    let kb = lin_atoms(b, sb, ty, atoms, norm_atom)?;
                    return ka.checked_add(kb);
                }
                "*" => {
                    // Linear only when one factor is a constant. Probe each
                    // side into a scratch map first so a non-linear product
                    // falls through to being an atom, untouched by halves.
                    let mut ma = BTreeMap::new();
                    let ka = lin_atoms(a, 1, ty, &mut ma, norm_atom)?;
                    let mut mb = BTreeMap::new();
                    let kb = lin_atoms(b, 1, ty, &mut mb, norm_atom)?;
                    let (m, k, s) = if ma.values().all(|(_, c)| *c == 0) {
                        (mb, kb, ka)
                    } else if mb.values().all(|(_, c)| *c == 0) {
                        (ma, ka, kb)
                    } else {
                        return add_atom(t, scale, ty, atoms, norm_atom);
                    };
                    let factor = s.checked_mul(scale)?;
                    for (key, (a, c)) in m {
                        merge_atom(atoms, key, a, c.checked_mul(factor)?)?;
                    }
                    return k.checked_mul(factor);
                }
                _ => {}
            }
        }
        // Ground `div` / `mod` / `abs`: fold exactly as `linearize` does
        // (overflow ⇒ give up on the whole term, as it would).
        match LinArith::linearize_status(t) {
            Ok(Some((m, k))) if m.is_empty() => return k.checked_mul(scale),
            Err(()) => return None,
            _ => {}
        }
    }
    add_atom(t, scale, ty, atoms, norm_atom)
}

fn add_atom(
    t: &Term,
    scale: i128,
    ty: &adsmt_core::Type,
    atoms: &mut BTreeMap<String, (Term, i128)>,
    norm_atom: &mut dyn FnMut(&Term) -> Term,
) -> Option<i128> {
    if t.type_of() != *ty {
        return None;
    }
    let a = norm_atom(t);
    let key = match a.kind() {
        TermInner::Var(v) => v.name.clone(),
        _ => a.to_string(),
    };
    merge_atom(atoms, key, a, scale)?;
    Some(0)
}

fn merge_atom(
    atoms: &mut BTreeMap<String, (Term, i128)>,
    key: String,
    a: Term,
    c: i128,
) -> Option<()> {
    match atoms.get_mut(&key) {
        Some((prev, pc)) => {
            // Same key, different term: we cannot order them canonically,
            // and merging them would equate distinct terms. Give up.
            if *prev != a {
                return None;
            }
            *pc = pc.checked_add(c)?;
        }
        None => {
            atoms.insert(key, (a, c));
        }
    }
    Some(())
}

/// The binary arithmetic operator `name`, typed for `ty`.
fn int_op(name: &str, ty: &adsmt_core::Type) -> Term {
    let bin = adsmt_core::Type::fun(ty.clone(), ty.clone())
        .and_then(|f| adsmt_core::Type::fun(ty.clone(), f));
    Term::const_(name, bin.expect("arith operator type"))
}

/// The integer literal `k` as the engine spells it.
///
/// The canonical spelling is `int:k` — that is what `LinArith::int_lit`
/// strips, and what producers emit. A bare `k` also PARSES, so writing that
/// here still round-trips through `linearize`, but it interns to a DIFFERENT
/// hash-consed term than the `int:k` the rest of the pipeline uses, and the
/// two then compare unequal. That is not hypothetical: it broke the
/// negated-goal mark, whose lookup is an exact term comparison.
fn int_num(k: i128, ty: &adsmt_core::Type) -> Option<Term> {
    Some(Term::const_(&format!("int:{k}"), ty.clone()))
}

/// The arithmetic sort an atom is over, when it is one.
///
/// `Some("Real")` if EITHER operand is Real — a Real touches the whole atom,
/// and a Real must never be handed to the integer reasoning.
fn atom_arith_sort(t: &Term) -> Option<&'static str> {
    let TermInner::App(outer, b) = t.kind() else { return None };
    let TermInner::App(head, a) = outer.kind() else { return None };
    let TermInner::Const(c) = head.kind() else { return None };
    if !matches!(
        c.name.as_str(),
        "<=" | "<" | ">=" | ">" | "=" | "le" | "lt" | "ge" | "gt" | "eq"
    ) {
        return None;
    }
    let (ta, tb) = (a.type_of().to_string(), b.type_of().to_string());
    if ta == "Real" || tb == "Real" {
        Some("Real")
    } else if ta == "Int" || tb == "Int" {
        Some("Int")
    } else {
        None
    }
}

/// An arithmetic head BOTH faces emit as interpreted but no theory here
/// implements, when applied in a way this theory could not fold.
///
/// The SMT-LIB face parses `abs`/`div`/`mod`/`/` (convert.rs) and the lu-kb
/// lowering emits the same names (`Int.abs` → `abs`, `Int.div` → `div`, …), so
/// the engine receives them looking interpreted while `LinArith` had no rule
/// for any of them. They reached UF, which cannot evaluate arithmetic, and the
/// combination answered a confident `sat`:
///
/// ```text
/// ⊢ abs(5) = 5        sat   (z3, cvc5: unsat)
/// ⊢ mod(7, 2) = 1     sat
/// ⊢ div(7, 2) = 3     sat
/// ```
///
/// Ground applications now FOLD (see `linearize_status`), so those three close.
/// What remains — a symbolic argument, or `div`/`mod` by zero, which SMT-LIB
/// leaves unspecified — is genuinely beyond this theory and must arm the
/// backstop rather than be dropped into a confident answer.
fn unimplemented_arith_head(t: &Term) -> Option<&'static str> {
    fn head_name(t: &Term) -> Option<&'static str> {
        let TermInner::Const(c) = t.kind() else { return None };
        // Only at a FUNCTION type: a bare `Const` named `abs` at sort Int is a
        // numeral-shaped name, not an application head.
        if !t.type_of().is_fun() {
            return None;
        }
        match c.name.as_str() {
            "abs" => Some("abs"),
            "div" => Some("div"),
            "mod" => Some("mod"),
            "/" => Some("/"),
            // The Galois transport handles `to_real(<var>) op <literal>` and
            // returns Accepted/Conflict there, so a `to_real` reaching the DROP
            // path is a shape it could not carry — arm rather than decide.
            "to_real" | "int2real" => Some("to_real"),
            _ => None,
        }
    }
    match t.kind() {
        TermInner::Const(_) => head_name(t),
        TermInner::App(f, x) => head_name(f).or_else(|| unimplemented_arith_head(f)).or_else(|| unimplemented_arith_head(x)),
        _ => None,
    }
}

/// A product neither of whose factors is a constant.
///
/// `linearize` declines it (a linear form has no `x·y` term) and the atom was
/// dropped with nothing armed, so the GROUND case folded while the symbolic one
/// answered a countermodel — an asymmetry that reads as a working feature:
///
/// ```text
/// ⊢ 2 * 3 = 6                 unsat  (folds)
/// x = 2 ∧ y = 3 ⊢ x * y = 6   sat    (dropped, z3/cvc5: unsat)
/// ```
fn has_nonlinear_product(t: &Term) -> bool {
    match t.kind() {
        TermInner::App(outer, b) => {
            if let TermInner::App(head, a) = outer.kind()
                && let TermInner::Const(c) = head.kind()
                && c.name == "*"
            {
                let ground = |x: &Term| {
                    matches!(LinArith::linearize_status(x), Ok(Some((ref m, _))) if m.is_empty())
                };
                if !ground(a) && !ground(b) {
                    return true;
                }
            }
            has_nonlinear_product(outer) || has_nonlinear_product(b)
        }
        _ => false,
    }
}

/// Does `t` contain an arithmetic-sorted numeral this theory cannot represent?
///
/// The bound store is `i128`, so a *decimal* literal (`0.5`, and now also
/// `1.0` — SMT-LIB sorts decimals Real, and the parser stopped mislabelling
/// them Int) does not linearize. Dropping such an atom is sound only with the
/// incompleteness backstop armed: `(and (<= v 0.5) (>= v 1.5))` has both
/// conjuncts dropped, and without the backstop `check` would report a
/// confident `Sat` for an unsatisfiable formula — the
/// "a fallback that drops constraints must never report sat/unsat" class.
///
/// The test is tight because an arithmetic-sorted BARE `Const` can only be a
/// numeral: operators are `Const`s at FUNCTION type, declared constants arrive
/// as `Var`s, and constructors carry their datatype's sort.
/// The integer variable under an `Int → Real` coercion.
///
/// The SORTS are checked, not just the head's spelling. Everything the
/// transport then does — reading the argument as an integer and transporting a
/// Real bound onto it by the floor/ceiling adjoints — is only valid for a
/// genuine `Int → Real` coercion applied to an `Int`. A same-named symbol at
/// any other type (a datatype constructor, a user function on the SMT-LIB face)
/// would otherwise be transported as if it were one.
fn dest_to_real(t: &Term) -> Option<String> {
    let TermInner::App(f, x) = t.kind() else { return None };
    let TermInner::Const(c) = f.kind() else { return None };
    if c.name != "to_real" && c.name != "int2real" {
        return None;
    }
    // head : Int -> Real
    let (dom, cod) = f.type_of().dest_fun()?;
    if dom.to_string() != "Int" || cod.to_string() != "Real" {
        return None;
    }
    let TermInner::Var(v) = x.kind() else { return None };
    if v.ty.to_string() != "Int" {
        return None;
    }
    Some(v.name.clone())
}

fn parse_real_lit(t: &Term) -> Option<(i128, i128)> {
    if let TermInner::Const(c) = t.kind() {
        let s = c.name.strip_prefix("real:").unwrap_or(&c.name);
        let (is_neg, s) = if let Some(rest) = s.strip_prefix('-') {
            (true, rest)
        } else {
            (false, s)
        };
        if let Some((int_part, frac_part)) = s.split_once('.') {
            let num_str = format!("{int_part}{frac_part}");
            let mut num: i128 = num_str.parse().ok()?;
            if is_neg {
                num = -num;
            }
            let pow = frac_part.len() as u32;
            let den = 10i128.checked_pow(pow)?;
            return Some((num, den));
        } else if let Ok(mut num) = s.parse::<i128>() {
            if is_neg {
                num = -num;
            }
            return Some((num, 1));
        }
    }
    None
}

fn has_unrepresentable_numeral(t: &Term) -> bool {
    match t.kind() {
        TermInner::Const(c) => {
            let ty = t.type_of();
            let arith = matches!(ty.to_string().as_str(), "Int" | "Real");
            // NOT `&& parse_real_lit(t).is_none()`. A decimal PARSES as a
            // rational, but the bound store is `i128` — parsing it is not
            // representing it. Excusing decimals here disarmed the backstop on
            // exactly the atoms that need it: `(= -1 4.25)` is unsatisfiable
            // and came back a confident `sat`, because the reduction declined
            // the atom, nothing armed, and UF cannot see that two numerals
            // differ. A randomized LRA differential found several per thousand.
            //
            // The `to_real` transport is unaffected: it consumes decimals in
            // the shapes it recognises and returns `Accepted`/`Conflict`, so
            // those atoms never reach this predicate — it is consulted only on
            // the DROP path (`arm_if_dropped_arith`).
            arith
                && c.name.strip_prefix("int:").unwrap_or(&c.name).parse::<i128>().is_err()
        }
        TermInner::App(f, x) => has_unrepresentable_numeral(f) || has_unrepresentable_numeral(x),
        _ => false,
    }
}

/// Destructure a comparison atom into its operator and two operands,
/// collapsing the spelling aliases the shape parsers accept.
fn dest_comparison(t: &Term) -> Option<(&'static str, Term, Term)> {
    let TermInner::App(outer, b) = t.kind() else { return None };
    let TermInner::App(head, a) = outer.kind() else { return None };
    let TermInner::Const(c) = head.kind() else { return None };
    let op = match c.name.as_str() {
        "<=" | "le" => "<=",
        "<" | "lt" => "<",
        ">=" | "ge" => ">=",
        ">" | "gt" => ">",
        _ => return None,
    };
    Some((op, a.clone(), b.clone()))
}

/// The complementary relation — what `¬(a op b)` asserts. A negated
/// comparison is a single bound, unlike a negated equality (a disjunction).
fn negate_cmp(op: &str) -> Option<&'static str> {
    Some(match op {
        "<=" => ">",
        "<" => ">=",
        ">=" => "<",
        ">" => "<=",
        _ => return None,
    })
}

/// The relation after multiplying both sides by a negative number.
fn flip_cmp(op: &str) -> Option<&'static str> {
    Some(match op {
        "<=" => ">=",
        "<" => ">",
        ">=" => "<=",
        ">" => "<",
        _ => return None,
    })
}

/// `k - sign·y`, or `None` if it leaves `i128`.
fn derive_bound(k: i128, sign: i128, y: i128) -> Option<i128> {
    k.checked_sub(sign.checked_mul(y)?)
}

/// The stored form of a strict upper bound `x < k`.
///
/// Under LIA the integer tightening `x < k ⇔ x ≤ k-1` is preferred (it lets
/// `0 < x < 1` close). When `k-1` does not exist (`k = i128::MIN`) the bound
/// is kept STRICT at `k` instead of wrapping — `(k, true)` is exactly what
/// LRA stores, it is a faithful representation, and the feasibility check
/// handles strictness. Never a wrapped number.
fn strict_upper(is_lia: bool, k: i128) -> BoundValue {
    match (is_lia, k.checked_sub(1)) {
        (true, Some(k1)) => (k1, false),
        _ => (k, true),
    }
}

/// The stored form of a strict lower bound `x > k`; see [`strict_upper`].
/// `x > i128::MAX` stays `(MAX, strict)` and still refutes `x < 0` — the
/// wrapped `x ≥ i128::MIN` it used to become refuted nothing.
fn strict_lower(is_lia: bool, k: i128) -> BoundValue {
    match (is_lia, k.checked_add(1)) {
        (true, Some(k1)) => (k1, false),
        _ => (k, true),
    }
}

/// `⌊m / d⌋` and `⌈m / d⌉`. Rust's `/` truncates toward zero, which is
/// neither, and the difference is the whole point here: rounding an integer
/// bound the wrong way either loses a solution or invents a conflict.
fn floor_div(m: i128, d: i128) -> Option<i128> {
    let q = m.checked_div(d)?;
    if m % d != 0 && ((m < 0) != (d < 0)) { q.checked_sub(1) } else { Some(q) }
}

fn ceil_div(m: i128, d: i128) -> Option<i128> {
    let q = m.checked_div(d)?;
    if m % d != 0 && ((m < 0) == (d < 0)) { q.checked_add(1) } else { Some(q) }
}

/// Does an existing `(op, k)` constraint dominate (i.e. imply) the candidate
/// `(op, k)` on the same virtual variable? Returns true when the existing entry
/// already proves the new one, so adding the new one is redundant.
///
/// CRITICAL (soundness): dominance is **direction-symmetric**. An upper-bound
/// op (`≤`/`<`) and a lower-bound op (`≥`/`>`) constrain *opposite* directions
/// of the virtual variable, so neither ever dominates the other — mixed
/// directions return `false`. Within one direction: for `≤` a smaller `k` is
/// stronger; for `≥` a larger `k` is stronger; at equal `k` the strict op (`<`
/// / `>`) dominates the non-strict. (The caller LIA-tightens first, so a plain
/// lexicographic compare suffices.)
///
/// Getting this wrong drops an FM-derived `x − y ≤ k` as "redundant" whenever a
/// `x − y > k'` is present (transitivity's `a ≤ b ∧ b ≤ c` derives `a ≤ c`
/// while `¬(a ≤ c)` stored `a − c > 0`): the derived upper bound never reaches
/// `two_var_same_pair_conflict`, which then never sees both directions → the
/// engine reports a spurious `sat`. The earlier one-sided guard (existing must
/// be `≤`/`<`) happened to suffice only because the sole caller always passes a
/// `≤`/`<` candidate; the symmetric form is correct for any caller.
fn existing_dominates(
    existing_op: &str,
    existing_k: i128,
    new_op: &str,
    new_k: i128,
) -> bool {
    let ex_le = matches!(existing_op, "<=" | "<");
    let nw_le = matches!(new_op, "<=" | "<");
    if ex_le != nw_le {
        // Opposite directions: an upper bound never proves a lower bound, or
        // vice versa.
        return false;
    }
    let ex_strict = matches!(existing_op, "<" | ">");
    let nw_strict = matches!(new_op, "<" | ">");
    let stronger_or_equal_k = if ex_le {
        existing_k < new_k // ≤: smaller k stronger
    } else {
        existing_k > new_k // ≥: larger k stronger
    };
    if stronger_or_equal_k {
        return true;
    }
    if existing_k == new_k {
        // ex stricter or equal ⇒ ex dominates nw.
        return ex_strict || !nw_strict;
    }
    false
}

/// Build a two-var constraint, normalizing a `sign = −1` lower-bound op
/// (`≥`/`>`) into its `≤`/`<` mirror so the whole pool has a uniform upper-bound
/// direction: `x − y ≥ k ⟺ y − x ≤ −k`, `x − y > k ⟺ y − x < −k`. The FM closure
/// (`fm_cross_eliminate`) only chains `≤`/`<`, so without normalization a chain
/// that passes through a `≥`/`>` link (e.g. `b ≥ c ∧ b < a ∧ c > a`, which is
/// `c ≤ b ∧ b < a ∧ c > a` ⟹ `c < a` contradicting `c > a`) is never closed and
/// the engine reports a spurious `sat`. The mirror is logically identical, so
/// this preserves meaning; `sign = +1` (the symmetric sum `x + y`) can't be
/// mirrored into `≤` without a negative coefficient and is left as-is (it has no
/// chainable middle variable anyway).
fn norm_two_var(x: String, y: String, sign: i128, op: &'static str, k: i128) -> TwoVar {
    if sign == -1 && matches!(op, ">=" | ">") {
        let mop = if op == ">=" { "<=" } else { "<" };
        TwoVar { x: y, y: x, sign: -1, op: mop, k: -k, origin: std::sync::Arc::from(&[][..]), src: None }
    } else {
        TwoVar { x, y, sign, op, k, origin: std::sync::Arc::from(&[][..]), src: None }
    }
}

/// Is a `0 op k`-style self-loop entry infeasible?
fn self_loop_infeasible(op: &str, k: i128) -> bool {
    match op {
        "<=" => k < 0,
        "<"  => k <= 0,
        ">=" => k > 0,
        ">"  => k >= 0,
        _ => false,
    }
}

impl LinArith {
    /// Project the live `bounds` and `two_vars` state into the
    /// `(BoundAtom, SumAtom)` shape consumed by the simplex
    /// backend. Used by the T#38 integration so the simplex sees
    /// the same problem the hand-rolled path is solving. Public
    /// only inside the crate.
    #[cfg(feature = "oxiz-math")]
    pub(crate) fn dump_for_simplex(
        &self,
    ) -> (
        Vec<crate::arith_simplex::BoundAtom>,
        Vec<crate::arith_simplex::SumAtom>,
    ) {
        let mut bounds = Vec::new();
        for (var, b) in &self.bounds {
            if let Some((k, strict)) = b.lower {
                bounds.push(crate::arith_simplex::BoundAtom {
                    var: var.clone(),
                    op: if strict { ">" } else { ">=" },
                    k,
                });
            }
            if let Some((k, strict)) = b.upper {
                bounds.push(crate::arith_simplex::BoundAtom {
                    var: var.clone(),
                    op: if strict { "<" } else { "<=" },
                    k,
                });
            }
        }
        let sums = self
            .two_vars
            .iter()
            .map(|tv| crate::arith_simplex::SumAtom {
                x: tv.x.clone(),
                y: tv.y.clone(),
                sign: tv.sign,
                op: tv.op,
                k: tv.k,
            })
            .collect();
        (bounds, sums)
    }
}

fn tighter_lower(a: BoundValue, b: BoundValue) -> BoundValue {
    if a.0 > b.0 { a }
    else if a.0 < b.0 { b }
    else { (a.0, a.1 || b.1) } // same value: strict wins
}

fn tighter_upper(a: BoundValue, b: BoundValue) -> BoundValue {
    if a.0 < b.0 { a }
    else if a.0 > b.0 { b }
    else { (a.0, a.1 || b.1) }
}

/// A pair group's `(lower, upper, lower_at, upper_at)`, the last two the
/// `two_vars` index each bound came from; see [`LinArith::pair_bound_groups`].
type PairBounds = (Option<BoundValue>, Option<BoundValue>, Option<usize>, Option<usize>);

/// Tighten `slot` with `new`, and keep `why_slot` describing where the
/// CURRENT value came from: it changes exactly when the value does (a
/// strictly tighter bound, or the same value turned strict).
fn merge_lower<T>(slot: &mut Option<BoundValue>, why_slot: &mut Option<T>, new: BoundValue, why: Option<T>) {
    let merged = slot.map_or(new, |old| tighter_lower(old, new));
    if *slot != Some(merged) {
        *slot = Some(merged);
        *why_slot = why;
    }
}

/// [`merge_lower`] for an upper bound.
fn merge_upper<T>(slot: &mut Option<BoundValue>, why_slot: &mut Option<T>, new: BoundValue, why: Option<T>) {
    let merged = slot.map_or(new, |old| tighter_upper(old, new));
    if *slot != Some(merged) {
        *slot = Some(merged);
        *why_slot = why;
    }
}

/// Does the Farkas combination re-sum to a false bound — the check
/// `adsmt-cert` will run? A producer-side guard: a combination built from
/// leaves that did NOT refute would make a sound certificate fail its
/// re-check, so it is never emitted.
fn witness_refutes(w: &LinArithWitness) -> bool {
    if w.farkas.len() != w.bounds.len() {
        return false;
    }
    let mut coeffs: BTreeMap<&str, i128> = BTreeMap::new();
    let (mut rhs, mut strict) = (0i128, false);
    for (b, &m) in w.bounds.iter().zip(&w.farkas) {
        if m < 0 {
            return false;
        }
        let (sign, is_strict) = match b.op {
            BoundOp::Le => (1i128, false),
            BoundOp::Lt => (1, true),
            BoundOp::Ge => (-1, false),
            BoundOp::Gt => (-1, true),
            BoundOp::Eq | BoundOp::Ne => return false,
        };
        strict |= is_strict;
        let term = |c: i64| sign.checked_mul(i128::from(c)).and_then(|x| x.checked_mul(i128::from(m)));
        for (v, c) in &b.coeffs {
            let e = coeffs.entry(v.as_str()).or_default();
            match term(*c).and_then(|t| e.checked_add(t)) {
                Some(n) => *e = n,
                None => return false,
            }
        }
        match term(b.rhs).and_then(|t| rhs.checked_add(t)) {
            Some(n) => rhs = n,
            None => return false,
        }
    }
    coeffs.values().all(|c| *c == 0) && if strict { rhs <= 0 } else { rhs < 0 }
}

/// Every `Int`/`Real`-sorted variable in `t`, by name.
fn collect_arith_vars(t: &Term, out: &mut HashMap<String, Term>) {
    let mut stack = vec![t.clone()];
    let mut seen: std::collections::HashSet<Term> = std::collections::HashSet::new();
    while let Some(u) = stack.pop() {
        if !seen.insert(u.clone()) {
            continue;
        }
        match u.kind() {
            TermInner::Var(v) => {
                let ty = u.type_of().to_string();
                if (ty == "Int" || ty == "Real") && !out.contains_key(&v.name) {
                    out.insert(v.name.clone(), u.clone());
                }
            }
            TermInner::App(f, a) => {
                stack.push(f.clone());
                stack.push(a.clone());
            }
            TermInner::Lam(_, b) => stack.push(b.clone()),
            TermInner::Const(_) => {}
        }
    }
}

impl Theory for LinArith {
    fn name(&self) -> &'static str { self.name_ }

    /// Its OWN sort — `LinArith::lia()` takes Int, `LinArith::lra()` takes Real.
    ///
    /// Both instances are registered, and both used to claim both sorts, so
    /// every arithmetic atom went to both. That is where the false `unsat`s
    /// came from: the integer reasoning is not sound on reals (`2·v = 1` has
    /// no *integer* solution; `record_bound` rewrites `v > 0` to `v >= 1`).
    ///
    /// Fixing it HERE rather than by declining inside `assert` matters. The
    /// polite combination reads `handles_sort` to decide what to route, and it
    /// treats a specialized theory that returns `Ignored` for a non-equality
    /// atom over its own sort as a DROPPED theory meaning — it arms the
    /// `uninterpreted` backstop and the whole check degrades to `Unknown`.
    /// Declining in `assert` therefore turned every arithmetic atom into
    /// evidence of a lost meaning: measured, confident `sat` fell 466 → 90 on
    /// a 2000-query differential and three corpus rows went `unsat`/`sat` →
    /// `unknown`. Narrowing the declared sort instead means the atom is never
    /// routed to the wrong theory in the first place, so nothing is dropped
    /// and nothing arms.
    fn handles_sort(&self, ty: &Type) -> bool {
        ty.to_string() == if self.name_ == "LIA" { "Int" } else { "Real" }
    }

    fn assert(&mut self, lit: Literal) -> AssertResult {
        // Every bound and two-var entry recorded on this literal's behalf
        // names it as its source, and every variable in it is mapped back to
        // its term: the provenance a Farkas witness carries (see
        // `with_provenance`). `check` clears it, so a bound its propagation
        // DERIVES cites no source.
        collect_arith_vars(&lit.term, &mut self.key_terms);
        self.cur_src = Some((lit.term.clone(), lit.polarity));
        // BOTH `LinArith::lia()` and `LinArith::lra()` are registered, and
        // nothing used to keep them apart: every arithmetic atom went to both,
        // so LIA claimed atoms over `Real`. That is not merely redundant — the
        // integer reasoning is UNSOUND on reals. `2·v = 1` has no *integer*
        // solution, so LIA raised a conflict for a formula whose real solution
        // is `v = 0.5`; and `record_bound`'s integer tightening rewrites
        // `v > 0` to `v >= 1`, which no real has to satisfy, so `0 < v < 1`
        // closed as well. Both are false `unsat` — the dangerous direction.
        //
        // It was near-unreachable while any Real atom carrying a literal was a
        // parse-time type error. Making those parse (SMT-LIB § 3.6 numeral vs
        // decimal sorts + `Reals_Ints` overloading) exposed it at once: a
        // randomized Real differential found the false `unsat` on its first
        // pass, which is why the parser fix could not land on its own.
        //
        // `Ignored` here is ROUTING, not dropping — the sibling theory owns the
        // atom — so the incompleteness backstop must NOT arm.
        if self.name_ == "LIA" {
            if let Some(res) = self.try_assert_to_real_eq(&lit) {
                return res;
            }
            if let Some(res) = self.try_assert_to_real_comparison(&lit) {
                return res;
            }
        }
        if let Some(sort) = atom_arith_sort(&lit.term) {
            let mine = if self.name_ == "LIA" { "Int" } else { "Real" };
            if sort != mine {
                return AssertResult::Ignored;
            }
        }
        // rc.32.x — a *positive* equality over the arithmetic sort is a
        // conjunction of bounds: `x = k ⇔ x ≤ k ∧ x ≥ k`,
        // `x = y ⇔ x − y ≤ 0 ∧ x − y ≥ 0`. Accepting it (rather than
        // leaving every equality to UF — which cannot see that distinct
        // numerals are distinct, so `(= x 5) ∧ (= x 6)` would be a
        // spurious UF `sat`) keeps LIA complete on equalities and is the
        // numeral-distinctness half of the rc.32.x soundness fix. A
        // *disequality* `(not (= a b))` is a *disjunction* of strict
        // bounds that a single bound store can't represent — it stays
        // `Ignored` for UF's disequality reasoning (and the polite
        // backstop exempts equality-shaped atoms for the same reason).
        if lit.polarity && let Some((a, b)) = lit.term.dest_eq() {
            let var_lit = match (a.kind(), Self::int_lit(&b)) {
                (TermInner::Var(v), Some(k)) => Some((v.name.clone(), k)),
                _ => match (Self::int_lit(&a), b.kind()) {
                    (Some(k), TermInner::Var(v)) => Some((v.name.clone(), k)),
                    _ => None,
                },
            };
            if let Some((var, k)) = var_lit {
                for op in ["<=", ">="] {
                    if let Some(w) = self.record_bound(var.clone(), op, k) {
                        self.conflict = Some(w.clone());
                        return AssertResult::Conflict { witness: w };
                    }
                }
                return AssertResult::Accepted;
            }
            if let (TermInner::Var(vx), TermInner::Var(vy)) = (a.kind(), b.kind()) {
                self.push_asserted_two_var(norm_two_var(vx.name.clone(), vy.name.clone(), -1, "<=", 0));
                self.push_asserted_two_var(norm_two_var(vx.name.clone(), vy.name.clone(), -1, ">=", 0));
                return AssertResult::Accepted;
            }
            // `x = y ± k` (var = var ± literal): an OFFSET two-var equality
            // `x − y = ±k`. Needed by the Peano `IntegerLike` bridge's
            // image relations `img(succ s) = img(s) + 1`; generally useful.
            let offset = match a.kind() {
                TermInner::Var(vx) => Self::dest_var_offset(&b).map(|(vy, k)| (vx.name.clone(), vy, k)),
                _ => None,
            }
            .or_else(|| match b.kind() {
                TermInner::Var(vx) => Self::dest_var_offset(&a).map(|(vy, k)| (vx.name.clone(), vy, k)),
                _ => None,
            });
            if let Some((vx, vy, k)) = offset {
                // x = y + k  ⟺  x − y = k.
                self.push_asserted_two_var(norm_two_var(vx.clone(), vy.clone(), -1, "<=", k));
                self.push_asserted_two_var(norm_two_var(vx, vy, -1, ">=", k));
                return AssertResult::Accepted;
            }
            // #348 — general linear-equality normalization for a COMPOUND
            // equality the shape handlers above did not claim. Reduce `a − b` to
            // `Σ cᵢ·xᵢ + c`:
            //   • 0 variables → `c = 0`: `c ≠ 0` is unsat (`(= 4 (- j j))` ⤳
            //     `4 = 0`); `c = 0` is trivially true.
            //   • 1 variable  → `c1·x + c = 0` → `x = −c/c1`: under LIA, `c1 ∤ c`
            //     is unsat (`(= i (+ (+ j j) (- i 3)))` ⤳ `2j = 3`), else pin `x`
            //     to the integer value via its bounds.
            // (≥2 variables, a non-integer LRA value, or a non-linear shape ⇒
            // leave to UF / the two-var FM, exactly as before — sound, just
            // incomplete.) The reduction is exact, so this only ever DERIVES a
            // genuine `unsat`, never fabricates one.
            // `ca - cb` (and the per-variable subtractions below) can leave
            // `i128` for the verus prelude's `2^127`-scale constants; then the
            // reduction cannot be trusted and the atom must not be dropped
            // silently — see `dropped_arith_atom` at the fall-through.
            if let (Some((ma, ca)), Some((mb, cb))) =
                (Self::linearize(&a), Self::linearize(&b))
                && let Some(c) = ca.checked_sub(cb)
            {
                let mut diff = ma;
                let mut overflow = false;
                for (k, v) in mb {
                    let e = diff.entry(k).or_insert(0);
                    match e.checked_sub(v) {
                        Some(r) => *e = r,
                        None => overflow = true,
                    }
                }
                diff.retain(|_, v| *v != 0);
                if !overflow {
                    match diff.len() {
                        0 => {
                            if c != 0 {
                                let w = TheoryWitness::Opaque {
                                    kind: self.name_.into(),
                                    notes: format!(
                                        "linear equality reduces to the false ground equation {c} = 0"
                                    ),
                                };
                                self.conflict = Some(w.clone());
                                return AssertResult::Conflict { witness: w };
                            }
                            return AssertResult::Accepted; // `0 = 0`
                        }
                        1 => {
                            let (var, &coeff) = diff.iter().next().expect("len == 1");
                            let var = var.clone();
                            // `coeff·x + c = 0` → `x = −c / coeff` (coeff ≠ 0).
                            if let Some(neg_c) = c.checked_neg() {
                                let divides = neg_c % coeff == 0;
                                if !divides {
                                    if self.name_ == "LIA" {
                                        let w = TheoryWitness::Opaque {
                                            kind: "LIA".into(),
                                            notes: format!(
                                                "{coeff}·{var} = {neg_c} has no integer solution"
                                            ),
                                        };
                                        self.conflict = Some(w.clone());
                                        return AssertResult::Conflict { witness: w };
                                    }
                                    // LRA: a real solution exists ⇒ satisfiable
                                    // in isolation, but its value `−c/coeff` is
                                    // fractional and the bound store is integer
                                    // (`i128`), so we can't record it — it might
                                    // yet clash with another bound (`2x = 3 ∧
                                    // x ≥ 2`). Drop it, but arm the backstop so
                                    // `check` can't claim a confident Sat.
                                    self.note_incomplete(|| {
                                        format!("LRA {coeff}·{var} = {neg_c}: fractional bound not representable")
                                    });
                                } else {
                                    let val = neg_c / coeff;
                                    for op in ["<=", ">="] {
                                        if let Some(w) = self.record_bound(var.clone(), op, val) {
                                            self.conflict = Some(w.clone());
                                            return AssertResult::Conflict { witness: w };
                                        }
                                    }
                                    return AssertResult::Accepted;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            // Non-var/non-literal operands. A *multi-variable* linear equality
            // (`x + y = z`) is genuinely ours but the bound + two-var pool has
            // no slot for it — drop it, but arm the backstop (#351) so `check`
            // can't fabricate a Sat.
            //
            // The old comment continued: "A non-arithmetic shape (`(= (f x) 5)`)
            // linearizes to `None`, so `is_multivar_arith` is false and it stays
            // a pure UF literal — sound to leave for congruence." That is true
            // only when the OTHER side is a constant. It is FALSE when the other
            // side is an arithmetic expression over variables, because
            // congruence cannot evaluate `+`:
            //
            //     Add(a, a) = a + a          with  a = 1,  goal Add(a, a) = 2
            //
            // `linearize` gives `None` on the left and `2·a` on the right, so
            // `arith_atom_arity` — which needs BOTH sides — answers `None`,
            // `is_multivar_arith` is false, and the first backstop never arms.
            // The second one does not either: the atom IS equality-shaped, and
            // `Combination` only raises `uninterpreted` for a dropped
            // NON-equality (`polite.rs`, the `!is_eq_shaped` guard). A genuinely
            // arithmetic constraint was dropped with both backstops off and the
            // engine reported `sat`, against `unsat` from z3 AND cvc5.
            //
            // That is the fourth recurrence of the class in
            // `feedback_soundness_opaque_fallback` — "a fallback that drops
            // constraints must never report sat/unsat" — and the first on the
            // native path; the previous three were all delegation-side.
            //
            // So arm on the ASYMMETRIC case too, and narrowly: exactly one side
            // linearizes AND that side mentions a variable. Requiring the
            // variable is what keeps `(= (f x) 5)` on its old path — a constant
            // is something congruence CAN match against, so arming there would
            // trade a real completeness loss for no soundness gain.
            // #N3, the equality twin: `t = k` with `t` an Int/Real-sorted term
            // the linear parser cannot decompose (an application, a
            // selector). It stays UF's literal exactly as before — `Ignored`,
            // with whatever backstop it armed before — but its two bounds
            // `t ≤ k`, `t ≥ k` are recorded on `t`'s interface variable, so a
            // bound on the same term elsewhere (`sel(sk) ≥ 1` against
            // `sel(sk) = 0`) is now a conflict. Like the comparison case this
            // opens only the `unsat` direction: the bounds are facts about
            // the term's value, and `Ignored` keeps `sat` as conservative as
            // it was.
            let app_lit = match (Self::int_lit(&a), Self::int_lit(&b)) {
                (None, Some(k)) => Some((a.clone(), k)),
                (Some(k), None) => Some((b.clone(), k)),
                _ => None,
            };
            if let Some((t, k)) = app_lit
                && !matches!(t.kind(), TermInner::Var(_))
                && Self::linearize(&t).is_none()
                && let Some(var) = self.iface_name(&t)
            {
                for op in ["<=", ">="] {
                    if let Some(w) = self.record_bound(var.clone(), op, k) {
                        self.conflict = Some(w.clone());
                        return AssertResult::Conflict { witness: w };
                    }
                }
                self.arm_if_dropped_arith(&lit.term, "equality");
                return AssertResult::Ignored;
            }
            let asymmetric_arith = match (Self::linearize(&a), Self::linearize(&b)) {
                (Some((m, _)), None) | (None, Some((m, _))) => !m.is_empty(),
                _ => false,
            };
            if Self::is_multivar_arith(&lit.term) || asymmetric_arith {
                self.note_incomplete(|| {
                    format!("arithmetic equality `{}` not representable", lit.term)
                });
            } else {
                self.arm_if_dropped_arith(&lit.term, "equality");
            }
            return AssertResult::Ignored;
        }
        // A *negative* equality `v ≠ k` (v a variable, k an integer
        // literal): record it so the LIA singleton rule can refute a
        // bound that pins `v` to the single value `k` (`0<v<2 ∧ v≠1`).
        // (A var-var or non-literal disequality stays for UF — a single
        // bound store can't represent it.)
        if !lit.polarity && let Some((a, b)) = lit.term.dest_eq() {
            let var_lit = match (a.kind(), Self::int_lit(&b)) {
                (TermInner::Var(v), Some(k)) => Some((v.name.clone(), k)),
                _ => match (Self::int_lit(&a), b.kind()) {
                    (Some(k), TermInner::Var(v)) => Some((v.name.clone(), k)),
                    _ => None,
                },
            };
            if let Some((var, k)) = var_lit {
                self.diseqs.push((var, k));
                return AssertResult::Accepted;
            }
            // A *variable-variable* disequality `x ≠ y`: record the (canonical)
            // pair. A single bound store can't carry the disjunction `x−y ≤ −1
            // ∨ x−y ≥ 1`, but `var_diseq_conflict` flags it when the two-var
            // closure later pins `x = y` (antisymmetry). UF still owns the
            // disequality for congruence; recording it here ADDS an entailed
            // conflict check, never drops a constraint.
            if let (TermInner::Var(vx), TermInner::Var(vy)) = (a.kind(), b.kind())
                && vx.name != vy.name
            {
                let (lo, hi) = if vx.name < vy.name {
                    (vx.name.clone(), vy.name.clone())
                } else {
                    (vy.name.clone(), vx.name.clone())
                };
                self.var_diseqs.push((lo, hi));
                return AssertResult::Accepted;
            }
            // A COMPOUND disequality with at most one variable is still ours:
            // reduce `a - b` to `Σ cᵢ·xᵢ + c` exactly as the equality path does.
            //   0 variables → `c ≠ 0` is a closed question.
            //   1 variable  → `c₁·x ≠ -c`, i.e. `x ≠ -c/c₁` — the same
            //                 `diseqs` entry the bare `v ≠ k` shape records,
            //                 so the LIA singleton rule can refute it.
            // Measured before this: `v0 = 1 ∧ ¬(0 = v0 + -1)` came back `sat` —
            // the disequality fell to UF, which cannot evaluate `v0 + -1`,
            // while LinArith, which knew `v0 = 1`, never saw it.
            if let (Some((ma, ca)), Some((mb, cb))) =
                (Self::linearize(&a), Self::linearize(&b))
                && let Some(c) = ca.checked_sub(cb)
            {
                let mut diff = ma;
                let mut overflow = false;
                for (k, v) in mb {
                    let e = diff.entry(k).or_insert(0);
                    match e.checked_sub(v) {
                        Some(r) => *e = r,
                        None => overflow = true,
                    }
                }
                diff.retain(|_, v| *v != 0);
                if !overflow {
                    match diff.len() {
                        0 => {
                            if c != 0 {
                                return AssertResult::Accepted; // `c ≠ 0` holds
                            }
                            let w = TheoryWitness::Opaque {
                                kind: self.name_.into(),
                                notes: "disequality reduces to the false ground fact 0 ≠ 0".into(),
                            };
                            self.conflict = Some(w.clone());
                            return AssertResult::Conflict { witness: w };
                        }
                        1 => {
                            let (var, &coeff) = diff.iter().next().expect("len == 1");
                            let var = var.clone();
                            if let Some(neg_c) = c.checked_neg() {
                                if neg_c % coeff != 0 {
                                    if self.name_ == "LIA" {
                                        // no integer ever equals the excluded value
                                        return AssertResult::Accepted;
                                    }
                                    self.note_incomplete(|| {
                                        format!("LRA disequality `{}`: fractional excluded value", lit.term)
                                    });
                                    return AssertResult::Ignored;
                                }
                                self.diseqs.push((var, neg_c / coeff));
                                return AssertResult::Accepted;
                            }
                        }
                        _ => {}
                    }
                }
            }
            // A *compound* disequality (`x + y ≠ z`) is dropped to UF, which can
            // only refute it by congruence (it can't evaluate the arithmetic),
            // so a model violating it could slip through as a confident Sat.
            // Arm the backstop (#351); a non-arithmetic disequality (`(f x) ≠ 5`)
            // linearizes to `None` and stays a sound pure-UF literal.
            if Self::is_multivar_arith(&lit.term) {
                let reason =
                    format!("multi-variable linear disequality `{}` not representable", lit.term);
                // A disequality is equality-shaped: UF keeps it either way.
                let _ = self.defer_multivar(&lit, true, reason);
            } else {
                self.arm_if_dropped_arith(&lit.term, "disequality");
            }
            return AssertResult::Ignored;
        }
        // Try two-variable comparison first (FM input).
        if let Some((x, sign, y, op, k)) = Self::parse_sum_comparison(&lit.term) {
            let final_op = if lit.polarity {
                op
            } else {
                match op { "<=" => ">", "<" => ">=", ">=" => "<", ">" => "<=", _ => return AssertResult::Ignored }
            };
            self.push_asserted_two_var(norm_two_var(x, y, sign, final_op, k));
            return AssertResult::Accepted;
        }
        if !lit.polarity {
            if let Some((var, op, k)) = Self::parse_comparison(&lit.term) {
                let neg_op = match op {
                    "<=" => ">", "<" => ">=",
                    ">=" => "<", ">" => "<=",
                    _ => return AssertResult::Ignored,
                };
                if let Some(w) = self.record_bound(var, neg_op, k) {
                    self.conflict = Some(w.clone());
                    return AssertResult::Conflict { witness: w };
                }
                return AssertResult::Accepted;
            }
            // #N3 — the operand is not a bare `Var` but IS Int/Real-sorted
            // (a UF application). Carry the bound over an interface variable
            // instead of losing the atom.
            if let Some((var, op, k)) = self.parse_comparison_iface(&lit.term) {
                let neg_op = match op {
                    "<=" => ">",
                    "<" => ">=",
                    ">=" => "<",
                    ">" => "<=",
                    _ => return AssertResult::Ignored,
                };
                if let Some(w) = self.record_bound(var, neg_op, k) {
                    self.conflict = Some(w.clone());
                    return AssertResult::Conflict { witness: w };
                }
                // DELIBERATELY `Ignored`, not `Accepted`. The bound is recorded
                // — so `check` can now derive a genuine `Unsat` it previously
                // could not — but the atom's meaning is only PARTLY captured:
                // arithmetic sees an opaque value where the formula has a
                // function application, and nothing here discharges the
                // Nelson-Oppen arrangement between that value and EUF's view of
                // the same term. Reporting `Accepted` would switch off the
                // polite combination's `uninterpreted` backstop and let a `Sat`
                // through on an unchecked arrangement — exactly the failure the
                // delegated engine hit as #434 after its own #429. `Ignored`
                // keeps the `Sat` direction exactly as conservative as before
                // while opening the `Unsat` direction.
                return AssertResult::Ignored;
            }
            // Before dropping it: the shape parsers match shapes, so an atom
            // that says a representable thing in an unnamed shape is still
            // ours. Reduce to the normal form and see.
            if let Some(r) = self.assert_general_comparison(&lit) {
                return r;
            }
            // A negated multi-variable comparison the 1-var/2-var parsers
            // didn't claim (e.g. `(not (<= (+ x y z) 5))`) is dropped — arm
            // the backstop (#351) so `check` can't fabricate a Sat.
            if Self::is_multivar_arith(&lit.term) {
                let reason =
                    format!("multi-variable linear comparison `{}` not representable", lit.term);
                return self.defer_multivar(&lit, false, reason);
            }
            self.arm_if_dropped_arith(&lit.term, "comparison");
            return AssertResult::Ignored;
        }
        if let Some((var, op, k)) = Self::parse_comparison(&lit.term) {
            if let Some(w) = self.record_bound(var, op, k) {
                self.conflict = Some(w.clone());
                return AssertResult::Conflict { witness: w };
            }
            return AssertResult::Accepted;
        }
        // #N3 — same widening as the negated branch above; see there for why
        // this returns `Ignored` despite having recorded the bound.
        if let Some((var, op, k)) = self.parse_comparison_iface(&lit.term) {
            if let Some(w) = self.record_bound(var, op, k) {
                self.conflict = Some(w.clone());
                return AssertResult::Conflict { witness: w };
            }
            return AssertResult::Ignored;
        }
        // Same as the negated branch above — normal form before dropping.
        if let Some(r) = self.assert_general_comparison(&lit) {
            return r;
        }
        // A multi-variable comparison (`x + y + z ≤ 5`) the 1-var/2-var parsers
        // couldn't represent — arm the backstop (#351). Non-arithmetic atoms
        // linearize to `None` and stay sound pure-UF / other-theory literals.
        if Self::is_multivar_arith(&lit.term) {
            let reason =
                format!("multi-variable linear comparison `{}` not representable", lit.term);
            return self.defer_multivar(&lit, false, reason);
        }
        self.arm_if_dropped_arith(&lit.term, "comparison");
        AssertResult::Ignored
    }

    fn check(&mut self) -> CheckResult {
        // Nothing `check` records was asserted: see `cur_src`.
        self.cur_src = None;
        // Stage 1: cross-pair FM elimination to detect chain-driven
        // inconsistencies (e.g. `x ≤ y, y ≤ z, z ≤ x - 1`).
        if let Some(w) = self.fm_cross_eliminate() {
            self.conflict = Some(w.clone());
            return CheckResult::Unsat { witness: w };
        }
        // Stage 1b: direct same-pair clash — run AFTER FM so it also
        // tests the transitively-derived `≤` constraints against the
        // `≥`/`>` constraints FM itself ignores. Catches the EUF-shared
        // equality conflict `x = y ∧ x > y` (and `x = y = z ∧ x > z`).
        if let Some(w) = self.two_var_same_pair_conflict() {
            self.conflict = Some(w.clone());
            return CheckResult::Unsat { witness: w };
        }
        // Stage 1c: integer singleton-bound vs disequality (`0<x<2 ∧ x≠1`).
        // After FM/bound closure so a derived singleton is also caught.
        if let Some(w) = self.singleton_diseq_conflict() {
            self.conflict = Some(w.clone());
            return CheckResult::Unsat { witness: w };
        }
        // Stage 1d: variable-variable disequality vs a pair pinned to equality
        // (`x ≤ y ∧ y ≤ x ∧ x ≠ y` — antisymmetry). After FM so a transitively
        // pinned `x = y` is also caught.
        if let Some(w) = self.var_diseq_conflict() {
            self.conflict = Some(w.clone());
            return CheckResult::Unsat { witness: w };
        }
        // Stage 2: use single-variable bounds to drive multi-variable
        // constraints into tightened single-variable bounds.
        if let Some(w) = self.propagate_two_var_via_bounds() {
            self.conflict = Some(w.clone());
            return CheckResult::Unsat { witness: w };
        }
        // Stage 3 (T#38, oxiz-math feature only): downgrade an
        // otherwise-Sat verdict if the Simplex backend independently
        // refutes the bounds + two-var pool. Hand-rolled propagation
        // is incomplete on more complex LP cases (e.g. fractional
        // tightenings the FM closure can't see), so the simplex
        // catches conflicts the FM/bound path misses.
        #[cfg(feature = "oxiz-math")]
        if self.conflict.is_none() {
            let (bounds, sums) = self.dump_for_simplex();
            if let Ok(false) = crate::arith_simplex::check(&bounds, &sums) {
                let w = TheoryWitness::Opaque {
                    kind: self.name_.into(),
                    notes: "simplex backend refuted the bounds + two-var pool".into(),
                };
                self.conflict = Some(w.clone());
                return CheckResult::Unsat { witness: w };
            }
        }
        // A dropped multi-variable literal the bounds do not entail is a lost
        // constraint after all: arm the backstop for it now (see `Deferred`).
        if self.conflict.is_none() && self.incomplete.is_none() {
            if let Some(d) = self.deferred.iter().find(|d| !self.deferred_entailed(d)) {
                let reason = d.reason.clone();
                self.note_incomplete(|| reason);
            }
        }
        match &self.conflict {
            Some(w) => CheckResult::Unsat { witness: w.clone() },
            // #351 — no conflict found, but if a multi-variable constraint was
            // dropped the hand-rolled pool never *saw* it, so a `Sat` here would
            // be unsound (the soundness asymmetry: dropping a constraint
            // preserves Unsat, destroys Sat). Downgrade to the sound `Unknown`;
            // OxiZ delegation recovers the precise verdict.
            None => match &self.incomplete {
                Some(reason) => CheckResult::Unknown { reason: reason.clone() },
                // #65 — the two-variable closure is INCOMPLETE in a way the
                // `incomplete` flag never learned about, so a `Sat` resting on
                // it is not trustworthy either.
                //
                // `fm_cross_eliminate` chains two entries only when the first
                // has `sign == -1` and the shared variable sits in ITS `y` slot
                // and the other's `x` slot. That test is POSITIONAL, while
                // `norm_two_var` does not sort the pair by name — it only flips
                // `sign == -1` entries whose operator is `>=`/`>`. So a chain
                // whose shared variable lands in the `y` slot of both entries is
                // simply never attempted. Two measured false-SATs, both against
                // `unsat` from z3 AND cvc5:
                //
                //   A  x+y <= 0, z-y <= 0, x+z >= 1
                //      (add the first two: x+z <= 0. Rational-level — the
                //       closure just never adds them.)
                //   B  x = y, x+y <= 1, x+y >= 1
                //      (forces 2x = 1, which has no integer solution. Needs the
                //       octagon diagonal tightening, which does not exist.)
                //
                // Until the closure is replaced (an octagon DBM over the 2n
                // signed literals with Floyd-Warshall and integer tightening is
                // the standard answer, and is what makes `±x ±y <= k` complete),
                // a `Sat` is only trustworthy when the pool holds nothing the
                // closure can fail to chain. `sign == +1` entries are exactly
                // those — they can never serve as the `a` of a chain — and an
                // `x == y` self-pair is the shape the tightening would own.
                //
                // Sound by the same asymmetry as #351: this only ever turns a
                // `Sat` into `Unknown`. Every `Unsat` the pool finds is still
                // reported, so nothing that works today stops working.
                None if self.has_unattempted_chain() =>
                {
                    CheckResult::Unknown {
                        reason: "two-variable closure cannot chain a `x + y` entry \
                                 (#65); Sat withheld"
                            .to_string(),
                    }
                }
                None => CheckResult::Sat,
            },
        }
    }

    fn explain(&self) -> Option<TheoryWitness> { self.conflict.clone() }

    fn cardinality_witness(&self, sort: &Type) -> PoliteWitness {
        PoliteWitness { sort: format!("{sort}"), upper_bound: None }
    }

    fn push(&mut self) {
        self.scope_stack.push((
            self.bounds.clone(),
            self.two_vars.clone(),
            self.diseqs.clone(),
            self.var_diseqs.clone(),
            self.incomplete.clone(),
            self.deferred.clone(),
        ));
    }

    fn pop(&mut self, levels: u32) {
        for _ in 0..levels {
            if let Some((b, tv, dq, vdq, inc, dfr)) = self.scope_stack.pop() {
                self.deferred = dfr;
                self.bounds = b;
                self.two_vars = tv;
                self.diseqs = dq;
                self.var_diseqs = vdq;
                // A popped constraint is un-dropped: restore the
                // incompleteness flag to its value at the matching `push`.
                self.incomplete = inc;
            }
        }
        self.conflict = None;
    }

    fn reset(&mut self) {
        self.bounds.clear();
        self.two_vars.clear();
        self.diseqs.clear();
        self.var_diseqs.clear();
        self.conflict = None;
        self.incomplete = None;
        self.deferred.clear();
        self.scope_stack.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use adsmt_core::{Kind, Term, Type};

    fn int_ty() -> Type { Type::const_("Int", Kind::Type) }

    fn le_term(var: &str, k: i128) -> Term {
        let op_ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
        let op = Term::const_("<=", op_ty);
        let x = Term::var(var, int_ty());
        let lit = Term::const_(&format!("int:{k}"), int_ty());
        Term::app(Term::app(op, x).unwrap(), lit).unwrap()
    }

    fn ge_term(var: &str, k: i128) -> Term {
        let op_ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
        let op = Term::const_(">=", op_ty);
        let x = Term::var(var, int_ty());
        let lit = Term::const_(&format!("int:{k}"), int_ty());
        Term::app(Term::app(op, x).unwrap(), lit).unwrap()
    }

    #[test]
    fn bound_propagation_consistent_is_sat() {
        let mut t = LinArith::lia();
        // x ≥ 0, x ≤ 10
        t.assert(Literal::positive(ge_term("x", 0)).unwrap());
        t.assert(Literal::positive(le_term("x", 10)).unwrap());
        assert!(matches!(t.check(), CheckResult::Sat));
    }

    #[test]
    fn contradictory_bounds_is_unsat() {
        let mut t = LinArith::lia();
        // x ≥ 5, x ≤ 3
        t.assert(Literal::positive(ge_term("x", 5)).unwrap());
        let r = t.assert(Literal::positive(le_term("x", 3)).unwrap());
        assert!(matches!(r, AssertResult::Conflict { .. }));
    }

    #[test]
    fn positive_equality_to_numeral_records_bounds_and_conflicts() {
        // rc.32.x — `x = 5` is `x ≤ 5 ∧ x ≥ 5`; then `x = 6` tightens
        // the lower bound to 6, conflicting with `x ≤ 5`. This numeral
        // distinctness is exactly what UF alone cannot see, so LinArith
        // accepting positive equalities closes the `(= x 5) ∧ (= x 6)`
        // unsound-`sat` hole.
        let mut t = LinArith::lia();
        let x = Term::var("x", int_ty());
        let e5 = Term::mk_eq(x.clone(), Term::const_("int:5", int_ty())).unwrap();
        let e6 = Term::mk_eq(x, Term::const_("int:6", int_ty())).unwrap();
        assert!(matches!(
            t.assert(Literal::positive(e5).unwrap()),
            AssertResult::Accepted
        ));
        let r = t.assert(Literal::positive(e6).unwrap());
        assert!(matches!(r, AssertResult::Conflict { .. }));
    }

    fn binop(op: &str, a: Term, b: Term) -> Term {
        let ft = Type::fun(int_ty(), Type::fun(int_ty(), int_ty()).unwrap()).unwrap();
        Term::app(Term::app(Term::const_(op, ft), a).unwrap(), b).unwrap()
    }

    #[test]
    fn multivar_equality_drops_to_unknown_not_false_sat() {
        // #351 — `x + y = z ∧ x = 1 ∧ y = 1 ∧ z = 3` is UNSAT (1 + 1 = 2 ≠ 3),
        // but the bound + two-var pool has no slot for the three-variable
        // equality, so it's dropped. A confident `Sat` would be unsound; the
        // backstop downgrades the verdict to `Unknown` (OxiZ delegation then
        // recovers the precise `unsat`).
        let mut t = LinArith::lia();
        let x = Term::var("x", int_ty());
        let y = Term::var("y", int_ty());
        let z = Term::var("z", int_ty());
        let sum_eq = Term::mk_eq(binop("+", x.clone(), y.clone()), z.clone()).unwrap();
        assert!(matches!(
            t.assert(Literal::positive(sum_eq).unwrap()),
            AssertResult::Ignored
        ));
        t.assert(Literal::positive(Term::mk_eq(x, Term::const_("int:1", int_ty())).unwrap()).unwrap());
        t.assert(Literal::positive(Term::mk_eq(y, Term::const_("int:1", int_ty())).unwrap()).unwrap());
        t.assert(Literal::positive(Term::mk_eq(z, Term::const_("int:3", int_ty())).unwrap()).unwrap());
        assert!(
            matches!(t.check(), CheckResult::Unknown { .. }),
            "a dropped multi-variable equality must NOT yield a confident Sat"
        );
    }

    #[test]
    fn multivar_equality_pop_restores_completeness() {
        // The incompleteness flag is scoped: popping the level that asserted the
        // unrepresentable equality un-drops it, so the cleared state is a
        // confident Sat again.
        let mut t = LinArith::lia();
        t.push();
        let x = Term::var("x", int_ty());
        let y = Term::var("y", int_ty());
        let z = Term::var("z", int_ty());
        let sum_eq = Term::mk_eq(binop("+", x, y), z).unwrap();
        t.assert(Literal::positive(sum_eq).unwrap());
        assert!(matches!(t.check(), CheckResult::Unknown { .. }));
        t.pop(1);
        assert!(
            matches!(t.check(), CheckResult::Sat),
            "popping the dropped constraint must restore a confident Sat"
        );
    }

    #[test]
    fn non_arith_compound_equality_stays_sat() {
        // `(= (f x) 5)` is genuinely UF's — `(f x)` does not linearize, so it is
        // NOT counted as a dropped arithmetic constraint and LIA stays Sat in
        // isolation (UF owns the congruence). The backstop must not over-fire.
        let mut t = LinArith::lia();
        let fx = {
            let ft = Type::fun(int_ty(), int_ty()).unwrap();
            Term::app(Term::const_("f", ft), Term::var("x", int_ty())).unwrap()
        };
        let eq = Term::mk_eq(fx, Term::const_("int:5", int_ty())).unwrap();
        assert!(matches!(
            t.assert(Literal::positive(eq).unwrap()),
            AssertResult::Ignored
        ));
        assert!(
            matches!(t.check(), CheckResult::Sat),
            "a non-arithmetic compound equality must not trip the LIA backstop"
        );
    }

    #[test]
    fn multivar_comparison_drops_to_unknown() {
        // `x + y + z ≤ 5` is a three-variable comparison the 1-var/2-var parsers
        // can't claim — deferred, and with no bounds to entail it the verdict
        // downgrades to `Unknown` at `check`.
        let mut t = LinArith::lia();
        let x = Term::var("x", int_ty());
        let y = Term::var("y", int_ty());
        let z = Term::var("z", int_ty());
        let le_ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
        let sum = binop("+", binop("+", x, y), z);
        let cmp = Term::app(
            Term::app(Term::const_("<=", le_ty), sum).unwrap(),
            Term::const_("int:5", int_ty()),
        )
        .unwrap();
        assert!(matches!(
            t.assert(Literal::positive(cmp).unwrap()),
            AssertResult::Accepted
        ));
        assert!(matches!(t.check(), CheckResult::Unknown { .. }));
    }

    fn cmp3(op: &str, lhs: Term, k: i128) -> Term {
        let ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
        Term::app(Term::app(Term::const_(op, ty), lhs).unwrap(), Term::const_(&format!("int:{k}"), int_ty()))
            .unwrap()
    }

    /// A multi-variable literal the single-variable bounds ENTAIL is not a
    /// lost constraint: `n ≥ 1, w ≥ 0 ⊢ n + 2·w ≥ 0` (the lowering's
    /// closed-sum bound, lifted out of an `ite`).
    #[test]
    fn an_entailed_multivar_comparison_does_not_arm_the_backstop() {
        let mut t = LinArith::lia();
        let n = Term::var("n", int_ty());
        let w = Term::var("w", int_ty());
        for (v, k) in [(n.clone(), 1), (w.clone(), 0)] {
            assert!(matches!(t.assert(Literal::positive(cmp3(">=", v, k)).unwrap()), AssertResult::Accepted));
        }
        let two_w = binop("*", Term::const_("int:2", int_ty()), w.clone());
        let lit = cmp3(">=", binop("+", n.clone(), two_w.clone()), 0);
        t.assert(Literal::positive(lit).unwrap());
        assert!(matches!(t.check(), CheckResult::Sat), "entailed by the bounds");
        // Strict: `n + 2w > 0` is entailed too (n ≥ 1); `n + 2w > 1` is not.
        t.push();
        t.assert(Literal::positive(cmp3(">", binop("+", n.clone(), two_w.clone()), 0)).unwrap());
        assert!(matches!(t.check(), CheckResult::Sat));
        t.assert(Literal::positive(cmp3(">", binop("+", n.clone(), two_w.clone()), 1)).unwrap());
        assert!(matches!(t.check(), CheckResult::Unknown { .. }), "not entailed: backstop");
        t.pop(1);
        // The pop un-drops it: back to a decided `Sat`.
        assert!(matches!(t.check(), CheckResult::Sat));
        // A NEGATED literal is deferred with its polarity: `¬(n + 2w ≥ 0)` is
        // `n + 2w < 0`, which the bounds do not entail.
        t.push();
        t.assert(Literal::negative(cmp3(">=", binop("+", n, two_w), 0)).unwrap());
        assert!(!matches!(t.check(), CheckResult::Sat), "never a Sat on a refuted literal");
        t.pop(1);
    }

    /// An unbounded variable decides nothing: no entailment, backstop armed.
    #[test]
    fn a_multivar_comparison_over_an_unbounded_variable_stays_unknown() {
        let mut t = LinArith::lia();
        let n = Term::var("n", int_ty());
        let m = Term::var("m", int_ty());
        t.assert(Literal::positive(cmp3(">=", n.clone(), 1)).unwrap());
        let two_m = binop("*", Term::const_("int:2", int_ty()), m);
        t.assert(Literal::positive(cmp3(">=", binop("+", n, two_m), 0)).unwrap());
        assert!(matches!(t.check(), CheckResult::Unknown { .. }));
    }

    /// `app = k` records `app`'s bounds on its interface variable, so another
    /// bound on the same application conflicts (`sel(c) = 0 ∧ sel(c) ≥ 1`).
    #[test]
    fn an_application_equal_to_a_literal_bounds_its_interface_variable() {
        let mut t = LinArith::lia();
        let sel = Term::const_("sel", Type::fun(Type::const_("P", Kind::Type), int_ty()).unwrap());
        let c = Term::var("c", Type::const_("P", Kind::Type));
        let app = Term::app(sel, c).unwrap();
        let eq = Term::mk_eq(app.clone(), Term::const_("int:0", int_ty())).unwrap();
        // still UF's literal: `Ignored`, as before
        assert!(matches!(t.assert(Literal::positive(eq).unwrap()), AssertResult::Ignored));
        let r = t.assert(Literal::positive(cmp3(">=", app, 1)).unwrap());
        assert!(
            matches!(r, AssertResult::Conflict { .. }) || matches!(t.check(), CheckResult::Unsat { .. }),
            "{r:?}"
        );
    }

    #[test]
    fn compound_equality_zero_var_false_is_unsat() {
        // #348 — `(= 4 (- j j))` ⤳ `4 = 0` after cancellation: unsat. The shape
        // handlers don't claim a `(lit, compound)` equality, so it used to fall
        // through to UF, which merged `(- j j)` with `4` opaquely → spurious sat.
        let mut t = LinArith::lia();
        let j = Term::var("j", int_ty());
        let eq = Term::mk_eq(
            Term::const_("4", int_ty()),
            binop("-", j.clone(), j),
        )
        .unwrap();
        assert!(matches!(
            t.assert(Literal::positive(eq).unwrap()),
            AssertResult::Conflict { .. }
        ));
    }

    #[test]
    fn compound_equality_one_var_no_integer_solution_is_unsat() {
        // #348 — `(= i (+ (+ j j) (- i 3)))` ⤳ `i = 2j + i − 3` ⤳ `2j = 3`: no
        // integer solution under LIA → unsat.
        let mut t = LinArith::lia();
        let i = Term::var("i", int_ty());
        let j = Term::var("j", int_ty());
        let rhs = binop(
            "+",
            binop("+", j.clone(), j.clone()),
            binop("-", i.clone(), Term::const_("3", int_ty())),
        );
        let eq = Term::mk_eq(i, rhs).unwrap();
        assert!(matches!(
            t.assert(Literal::positive(eq).unwrap()),
            AssertResult::Conflict { .. }
        ));
    }

    #[test]
    fn compound_equality_one_var_integer_solution_pins_value() {
        // Soundness control: `(= (+ j j) 4)` ⤳ `2j = 4` ⤳ `j = 2` — satisfiable,
        // pinned to 2; a later `j = 3` then conflicts (the pin is recorded as a
        // bound, not silently dropped). Never a spurious unsat in isolation.
        let mut t = LinArith::lia();
        let j = Term::var("j", int_ty());
        let eq = Term::mk_eq(binop("+", j.clone(), j.clone()), Term::const_("4", int_ty())).unwrap();
        assert!(matches!(
            t.assert(Literal::positive(eq).unwrap()),
            AssertResult::Accepted
        ));
        assert!(matches!(t.check(), CheckResult::Sat));
        let e3 = Term::mk_eq(j, Term::const_("3", int_ty())).unwrap();
        assert!(matches!(
            t.assert(Literal::positive(e3).unwrap()),
            AssertResult::Conflict { .. }
        ));
    }

    #[test]
    fn compound_equality_tautology_stays_sat() {
        // Soundness control: `(= (+ i j) (+ j i))` ⤳ `0 = 0` — trivially true,
        // must stay sat (the fix must not turn a tautology into a conflict).
        let mut t = LinArith::lia();
        let i = Term::var("i", int_ty());
        let j = Term::var("j", int_ty());
        let eq = Term::mk_eq(binop("+", i.clone(), j.clone()), binop("+", j, i)).unwrap();
        assert!(matches!(
            t.assert(Literal::positive(eq).unwrap()),
            AssertResult::Accepted
        ));
        assert!(matches!(t.check(), CheckResult::Sat));
    }

    #[test]
    fn positive_equality_between_vars_is_accepted_and_consistent() {
        // `x = y` ⇒ `x − y ≤ 0 ∧ x − y ≥ 0`, accepted and satisfiable.
        let mut t = LinArith::lia();
        let x = Term::var("x", int_ty());
        let y = Term::var("y", int_ty());
        let eq = Term::mk_eq(x, y).unwrap();
        assert!(matches!(
            t.assert(Literal::positive(eq).unwrap()),
            AssertResult::Accepted
        ));
        assert!(matches!(t.check(), CheckResult::Sat));
    }

    fn gt_vars(x: &str, y: &str) -> Term {
        // `(> x y)`
        let op_ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
        let op = Term::const_(">", op_ty);
        Term::app(
            Term::app(op, Term::var(x, int_ty())).unwrap(),
            Term::var(y, int_ty()),
        )
        .unwrap()
    }

    #[test]
    fn shared_equality_against_strict_is_unsat() {
        // `x = y ∧ x > y` — the EUF-shared equality conflicts with the
        // strict inequality on the SAME pair. Was a spurious `sat` (the
        // interface-equality gap); the two-var same-pair check closes it.
        let mut t = LinArith::lia();
        let eq = Term::mk_eq(Term::var("x", int_ty()), Term::var("y", int_ty())).unwrap();
        t.assert(Literal::positive(eq).unwrap());
        t.assert(Literal::positive(gt_vars("x", "y")).unwrap());
        assert!(matches!(t.check(), CheckResult::Unsat { .. }));
    }

    #[test]
    fn shared_equality_against_mirrored_strict_is_unsat() {
        // `x = y ∧ y > x` — the comparison is stored under the mirrored
        // pair `(y, x)`; pair canonicalization must merge it with the
        // equality's `(x, y)` group.
        let mut t = LinArith::lia();
        let eq = Term::mk_eq(Term::var("x", int_ty()), Term::var("y", int_ty())).unwrap();
        t.assert(Literal::positive(eq).unwrap());
        t.assert(Literal::positive(gt_vars("y", "x")).unwrap());
        assert!(matches!(t.check(), CheckResult::Unsat { .. }));
    }

    #[test]
    fn shared_equality_against_nonstrict_stays_sat() {
        // `x = y ∧ x ≥ y` is satisfiable — the same-pair check must not
        // over-fire on a consistent non-strict bound.
        let mut t = LinArith::lia();
        let eq = Term::mk_eq(Term::var("x", int_ty()), Term::var("y", int_ty())).unwrap();
        let ge = {
            let op_ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
            Term::app(
                Term::app(Term::const_(">=", op_ty), Term::var("x", int_ty())).unwrap(),
                Term::var("y", int_ty()),
            )
            .unwrap()
        };
        t.assert(Literal::positive(eq).unwrap());
        t.assert(Literal::positive(ge).unwrap());
        assert!(matches!(t.check(), CheckResult::Sat));
    }

    #[test]
    fn var_literal_disequality_is_recorded_for_the_singleton_rule() {
        // `¬(x = 5)` over a var-vs-literal IS now interpreted: LinArith
        // records it so the integer singleton rule can refute a bound
        // that pins `x` to 5 (it used to be Ignored). It is still SAT on
        // its own (no bound pins x).
        let mut t = LinArith::lia();
        let x = Term::var("x", int_ty());
        let e5 = Term::mk_eq(x, Term::const_("int:5", int_ty())).unwrap();
        assert!(matches!(
            t.assert(Literal::negative(e5).unwrap()),
            AssertResult::Accepted
        ));
        assert!(matches!(t.check(), CheckResult::Sat));
    }

    #[test]
    fn var_var_disequality_is_recorded_for_the_antisymmetry_rule() {
        // `¬(x = y)` (var-var) is now Accepted and recorded so the two-var
        // closure can refute it once the pair is pinned to equality (UF still
        // independently owns it for congruence — the recording is additive).
        // On its own (no bounds pinning x = y) the theory stays Sat.
        let mut t = LinArith::lia();
        let x = Term::var("x", int_ty());
        let y = Term::var("y", int_ty());
        let exy = Term::mk_eq(x, y).unwrap();
        assert!(matches!(
            t.assert(Literal::negative(exy).unwrap()),
            AssertResult::Accepted
        ));
        assert!(matches!(t.check(), CheckResult::Sat), "x ≠ y alone is satisfiable");
    }

    #[test]
    fn antisymmetry_pins_equality_and_refutes_the_disequality() {
        // `x ≤ y ∧ y ≤ x ∧ x ≠ y` over LIA: the two ≤ pin x − y = 0, which the
        // recorded var-var disequality refutes (antisymmetry). Was a spurious
        // `sat` before the var_diseq_conflict rule.
        let mut t = LinArith::lia();
        let x = Term::var("x", int_ty());
        let y = Term::var("y", int_ty());
        let le = |a: Term, b: Term| {
            let op_ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
            Term::app(Term::app(Term::const_("<=", op_ty), a).unwrap(), b).unwrap()
        };
        assert!(matches!(t.assert(Literal::positive(le(x.clone(), y.clone())).unwrap()), AssertResult::Accepted));
        assert!(matches!(t.assert(Literal::positive(le(y.clone(), x.clone())).unwrap()), AssertResult::Accepted));
        let neq = Term::mk_eq(x, y).unwrap();
        assert!(matches!(t.assert(Literal::negative(neq).unwrap()), AssertResult::Accepted));
        assert!(matches!(t.check(), CheckResult::Unsat { .. }), "antisymmetry: x = y contradicts x ≠ y");
    }

    #[test]
    fn integer_singleton_bound_contradicts_disequality() {
        // `x > 4 ∧ x < 6 ∧ x ≠ 5` over LIA: the bounds pin x to [5,5]
        // (integer tightening), which `x ≠ 5` refutes. The integrality
        // (IntegerLike(Int)) is what makes the open interval a singleton.
        let mut t = LinArith::lia();
        let x = Term::var("x", int_ty());
        let lit = |v: &str, k: i128, op: &str| {
            let op_ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
            Term::app(
                Term::app(Term::const_(op, op_ty), Term::var(v, int_ty())).unwrap(),
                Term::const_(&format!("int:{k}"), int_ty()),
            )
            .unwrap()
        };
        t.assert(Literal::positive(lit("x", 4, ">")).unwrap());
        t.assert(Literal::positive(lit("x", 6, "<")).unwrap());
        let ne5 = Term::mk_eq(x, Term::const_("int:5", int_ty())).unwrap();
        t.assert(Literal::negative(ne5).unwrap());
        assert!(matches!(t.check(), CheckResult::Unsat { .. }));
    }

    #[test]
    fn real_strict_interval_disequality_stays_sat() {
        // The SAME `0 < x < 2 ∧ x ≠ 1` over LRA must stay SAT (x = 0.5):
        // LRA keeps strict bounds strict, so no non-strict singleton is
        // ever synthesized → the singleton rule is inert on reals.
        let mut t = LinArith::lra();
        let real_ty = Type::const_("Real", Kind::Type);
        let x = Term::var("x", real_ty.clone());
        let lit = |v: &str, k: i128, op: &str| {
            let op_ty =
                Type::fun(real_ty.clone(), Type::fun(real_ty.clone(), Type::bool_()).unwrap())
                    .unwrap();
            Term::app(
                Term::app(Term::const_(op, op_ty), Term::var(v, real_ty.clone())).unwrap(),
                Term::const_(&format!("int:{k}"), real_ty.clone()),
            )
            .unwrap()
        };
        t.assert(Literal::positive(lit("x", 0, ">")).unwrap());
        t.assert(Literal::positive(lit("x", 2, "<")).unwrap());
        let ne1 = Term::mk_eq(x, Term::const_("int:1", real_ty)).unwrap();
        t.assert(Literal::negative(ne1).unwrap());
        assert!(matches!(t.check(), CheckResult::Sat));
    }

    #[test]
    fn strict_equality_at_boundary_is_unsat() {
        let mut t = LinArith::lia();
        // x > 5, x ≤ 5
        let op_ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
        let gt = Term::const_(">", op_ty);
        let x = Term::var("x", int_ty());
        let five = Term::const_("int:5", int_ty());
        let gt_x_5 = Term::app(Term::app(gt, x).unwrap(), five).unwrap();
        t.assert(Literal::positive(gt_x_5).unwrap());
        let r = t.assert(Literal::positive(le_term("x", 5)).unwrap());
        assert!(matches!(r, AssertResult::Conflict { .. }));
    }

    #[test]
    fn negated_le_becomes_gt() {
        let mut t = LinArith::lia();
        // ¬(x ≤ 5) ≡ x > 5, then x ≤ 4 → conflict.
        t.assert(Literal::negative(le_term("x", 5)).unwrap());
        let r = t.assert(Literal::positive(le_term("x", 4)).unwrap());
        assert!(matches!(r, AssertResult::Conflict { .. }));
    }

    fn sum_le_term(x_name: &str, y_name: &str, k: i128) -> Term {
        let op_ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
        let plus_ty = Type::fun(int_ty(), Type::fun(int_ty(), int_ty()).unwrap()).unwrap();
        let plus = Term::const_("+", plus_ty);
        let le = Term::const_("<=", op_ty);
        let x = Term::var(x_name, int_ty());
        let y = Term::var(y_name, int_ty());
        let sum = Term::app(Term::app(plus, x).unwrap(), y).unwrap();
        let k_lit = Term::const_(&format!("int:{k}"), int_ty());
        Term::app(Term::app(le, sum).unwrap(), k_lit).unwrap()
    }


    /// The FM chain conflict carries a FARKAS witness: elimination adds
    /// constraints with coefficient 1, so the derived entry's provenance
    /// IS the combination. Before this the theory could say a cycle was
    /// infeasible but not which assertions made it so.
    #[test]
    fn an_fm_chain_conflict_carries_its_farkas_combination() {
        let mut t = LinArith::lia();
        t.assert(Literal::positive(diff_le_term("x", "y", 0)).unwrap());
        t.assert(Literal::positive(diff_le_term("y", "z", 0)).unwrap());
        t.assert(Literal::positive(diff_le_term("z", "x", -1)).unwrap());
        let CheckResult::Unsat { witness } = t.check() else {
            panic!("FM must refute the cycle");
        };
        let TheoryWitness::LinArith(w) = witness else {
            panic!("expected a Farkas witness, got {witness:?}");
        };
        assert_eq!(w.bounds.len(), w.farkas.len());
        assert!(!w.bounds.is_empty());
        // Every multiplier is nonnegative — FM only ever adds.
        assert!(w.farkas.iter().all(|m| *m >= 0), "{:?}", w.farkas);
    }


    /// The identities that produced a false `sat`. `n + 0` must become
    /// literally `n` — same hash-consed term — so UF's structural comparison
    /// sees one term and the disequality is an immediate conflict.
    #[test]
    fn canonical_linear_collapses_the_arithmetic_identities() {
        let n = Term::var("n", int_ty());
        // The canonical spelling of an integer literal is `int:k`.
        let zero = Term::const_("int:0", int_ty());
        let one = Term::const_("int:1", int_ty());
        let add = |a: Term, b: Term| {
            Term::app(Term::app(super::int_op("+", &int_ty()), a).unwrap(), b).unwrap()
        };
        let sub = |a: Term, b: Term| {
            Term::app(Term::app(super::int_op("-", &int_ty()), a).unwrap(), b).unwrap()
        };
        let mul = |a: Term, b: Term| {
            Term::app(Term::app(super::int_op("*", &int_ty()), a).unwrap(), b).unwrap()
        };

        // x + 0 = x, 0 + x = x, x * 1 = x
        assert_eq!(super::canonical_linear(&add(n.clone(), zero.clone())), Some(n.clone()));
        assert_eq!(super::canonical_linear(&add(zero.clone(), n.clone())), Some(n.clone()));
        assert_eq!(super::canonical_linear(&mul(n.clone(), one.clone())), Some(n.clone()));
        // x - x = 0
        assert_eq!(super::canonical_linear(&sub(n.clone(), n.clone())), Some(zero.clone()));
        // Nesting falls out of the same rule — no extra table entry.
        assert_eq!(
            super::canonical_linear(&add(add(n.clone(), zero.clone()), zero.clone())),
            Some(n.clone())
        );
        // A term already canonical is unchanged.
        assert_eq!(super::canonical_linear(&n), Some(n.clone()));
    }

    /// Build `a op b` for a comparison operator.
    fn cmp_term(op: &str, a: Term, b: Term) -> Term {
        let pred = Type::fun(int_ty(), Type::bool_())
            .and_then(|f| Type::fun(int_ty(), f))
            .unwrap();
        Term::app(Term::app(Term::const_(op, pred), a).unwrap(), b).unwrap()
    }

    fn ivar(n: &str) -> Term { Term::var(n, int_ty()) }
    fn ilit(k: i128) -> Term { Term::const_(&format!("int:{k}"), int_ty()) }
    fn iadd(a: Term, b: Term) -> Term {
        Term::app(Term::app(super::int_op("+", &int_ty()), a).unwrap(), b).unwrap()
    }
    fn imul(a: Term, b: Term) -> Term {
        Term::app(Term::app(super::int_op("*", &int_ty()), a).unwrap(), b).unwrap()
    }

    /// A comparison whose variables cancel is a closed question, and the
    /// shape parsers were leaving it open: measured, `1 > 0` and `n + 1 > n`
    /// both came back `unknown` on the SMT-LIB path.
    #[test]
    fn a_ground_comparison_is_decided_not_dropped() {
        // True ones are accepted and constrain nothing.
        for (op, a, b) in [
            (">", ilit(1), ilit(0)),
            (">=", ilit(0), ilit(0)),
            (">", iadd(ivar("n"), ilit(1)), ivar("n")),
            (">", iadd(ivar("n"), ilit(2)), iadd(ivar("n"), ilit(1))),
            (">=", imul(ilit(2), ivar("n")), iadd(ivar("n"), ivar("n"))),
        ] {
            let mut t = LinArith::lia();
            let r = t.assert(Literal::positive(cmp_term(op, a, b)).unwrap());
            assert!(matches!(r, AssertResult::Accepted), "{op}: {r:?}");
        }
        // False ones conflict on the spot.
        for (op, a, b) in [
            (">", ilit(0), ilit(1)),
            (">", ivar("n"), iadd(ivar("n"), ilit(1))),
            ("<", iadd(ivar("n"), ilit(1)), ivar("n")),
        ] {
            let mut t = LinArith::lia();
            let r = t.assert(Literal::positive(cmp_term(op, a, b)).unwrap());
            assert!(matches!(r, AssertResult::Conflict { .. }), "{op}: {r:?}");
        }
    }

    /// The conflict must carry a Farkas combination `Certificate::recheck`
    /// can replay, not an opaque note — the ground bound IS its own
    /// one-element combination.
    #[test]
    fn a_false_ground_comparison_carries_a_replayable_witness() {
        let mut t = LinArith::lia();
        let r = t.assert(Literal::positive(cmp_term(">", ilit(0), ilit(1))).unwrap());
        let AssertResult::Conflict { witness } = r else {
            panic!("`0 > 1` must conflict, got {r:?}");
        };
        let TheoryWitness::LinArith(w) = witness else {
            panic!("expected a Farkas witness, got {witness:?}");
        };
        assert_eq!(w.bounds.len(), 1);
        assert_eq!(w.farkas, vec![1]);
        assert!(w.bounds[0].coeffs.is_empty(), "a ground bound has no variables");
    }

    /// A negated comparison is the complementary one — a single bound,
    /// unlike a negated equality.
    #[test]
    fn a_negated_comparison_flips_rather_than_splitting() {
        // ¬(n + 1 > n)  is  n + 1 <= n  ⇒  1 <= 0, false.
        let mut t = LinArith::lia();
        let atom = cmp_term(">", iadd(ivar("n"), ilit(1)), ivar("n"));
        let r = t.assert(Literal::negative(atom).unwrap());
        assert!(matches!(r, AssertResult::Conflict { .. }), "{r:?}");
        // ¬(n > n + 1)  is  n <= n + 1  ⇒  -1 <= 0, true.
        let mut t = LinArith::lia();
        let atom = cmp_term(">", ivar("n"), iadd(ivar("n"), ilit(1)));
        let r = t.assert(Literal::negative(atom).unwrap());
        assert!(matches!(r, AssertResult::Accepted), "{r:?}");
    }

    /// Dividing by the coefficient has to round the way that keeps the bound
    /// IMPLIED. `2x < 3` is `x ≤ 1` under LIA — rounding to `x ≤ 2` would
    /// lose nothing but rounding `2x > 3` to `x ≥ 1` would admit `x = 1`,
    /// which violates it.
    #[test]
    fn a_one_variable_comparison_rounds_toward_the_integers() {
        // 2x < 3 ⇒ x ≤ 1: consistent with x = 1, contradictory with x ≥ 2.
        let mut t = LinArith::lia();
        t.assert(Literal::positive(cmp_term("<", imul(ilit(2), ivar("x")), ilit(3))).unwrap());
        assert!(matches!(
            t.assert(Literal::positive(cmp_term(">=", ivar("x"), ilit(2))).unwrap()),
            AssertResult::Conflict { .. }
        ));
        let mut t = LinArith::lia();
        t.assert(Literal::positive(cmp_term("<", imul(ilit(2), ivar("x")), ilit(3))).unwrap());
        assert!(!matches!(
            t.assert(Literal::positive(cmp_term(">=", ivar("x"), ilit(1))).unwrap()),
            AssertResult::Conflict { .. }
        ));
        // 2x > 3 ⇒ x ≥ 2: contradictory with x ≤ 1, consistent with x ≤ 2.
        let mut t = LinArith::lia();
        t.assert(Literal::positive(cmp_term(">", imul(ilit(2), ivar("x")), ilit(3))).unwrap());
        assert!(matches!(
            t.assert(Literal::positive(cmp_term("<=", ivar("x"), ilit(1))).unwrap()),
            AssertResult::Conflict { .. }
        ));
        let mut t = LinArith::lia();
        t.assert(Literal::positive(cmp_term(">", imul(ilit(2), ivar("x")), ilit(3))).unwrap());
        assert!(!matches!(
            t.assert(Literal::positive(cmp_term("<=", ivar("x"), ilit(2))).unwrap()),
            AssertResult::Conflict { .. }
        ));
        // Negative coefficients flip the relation: -2x < 3 ⇒ x ≥ -1.
        let mut t = LinArith::lia();
        t.assert(Literal::positive(cmp_term("<", imul(ilit(-2), ivar("x")), ilit(3))).unwrap());
        assert!(matches!(
            t.assert(Literal::positive(cmp_term("<=", ivar("x"), ilit(-2))).unwrap()),
            AssertResult::Conflict { .. }
        ));
    }

    /// LRA cannot represent a fractional bound in the `i128` store, and
    /// rounding it would FABRICATE conflicts — `x ≤ 1.5` is not `x ≤ 1`.
    /// Dropping it is only sound with the incompleteness backstop armed.
    #[test]
    fn lra_declines_a_fractional_bound_rather_than_rounding_it() {
        let mut t = LinArith::lra();
        let r = t.assert(Literal::positive(cmp_term("<=", imul(ilit(2), ivar("x")), ilit(3))).unwrap());
        assert!(matches!(r, AssertResult::Ignored), "{r:?}");
        // x = 2 violates x ≤ 1.5, so a rounded-down bound would have made
        // this a conflict. It must not be one.
        assert!(!matches!(
            t.assert(Literal::positive(cmp_term(">=", ivar("x"), ilit(2))).unwrap()),
            AssertResult::Conflict { .. }
        ));
    }

    /// A two-variable comparison stays with the existing pool — the new
    /// reduction only runs where the shape parsers have already declined.
    #[test]
    fn a_multi_variable_comparison_is_left_to_the_existing_pool() {
        let mut t = LinArith::lia();
        let atom = cmp_term(">=", ivar("n"), ivar("m"));
        let r = t.assert(Literal::positive(atom).unwrap());
        assert!(matches!(r, AssertResult::Accepted), "{r:?}");
        assert!(matches!(t.check(), CheckResult::Sat { .. }), "n >= m is satisfiable");
    }

    /// The integer reasoning must never touch a Real. Both `LinArith`
    /// instances are registered, and both used to declare BOTH sorts, so every
    /// arithmetic atom went to both — and integer reasoning on reals is a
    /// false `unsat`: `2·v = 1` has the real solution `v = 0.5`.
    #[test]
    fn lia_and_lra_declare_only_their_own_sort() {
        let int = int_ty();
        let real = Type::const_("Real", Kind::Type);
        assert!(LinArith::lia().handles_sort(&int));
        assert!(!LinArith::lia().handles_sort(&real), "LIA must not claim Real");
        assert!(LinArith::lra().handles_sort(&real));
        assert!(!LinArith::lra().handles_sort(&int), "LRA must not claim Int");
    }

    /// `2·x = 1` is unsat over the integers and SAT over the reals. The
    /// divisibility rule is what makes the difference, so it must fire for LIA
    /// and stay silent for LRA.
    #[test]
    fn the_divisibility_rule_is_integer_only() {
        let two_x = imul(ilit(2), ivar("x"));
        let mut t = LinArith::lia();
        assert!(
            matches!(t.assert(Literal::positive(Term::mk_eq(two_x.clone(), ilit(1)).unwrap()).unwrap()),
                     AssertResult::Conflict { .. }),
            "2x = 1 has no integer solution"
        );
        let mut t = LinArith::lra();
        assert!(
            !matches!(t.assert(Literal::positive(Term::mk_eq(two_x, ilit(1)).unwrap()).unwrap()),
                      AssertResult::Conflict { .. }),
            "2x = 1 IS solvable over the reals (x = 0.5)"
        );
    }

    /// `record_bound` rewrites `x > k` to `x >= k+1` — true of integers, false
    /// of reals. `0 < x < 1` must close under LIA and NOT under LRA.
    #[test]
    fn strict_bound_tightening_is_integer_only() {
        let mut t = LinArith::lia();
        t.assert(Literal::positive(cmp_term(">", ivar("x"), ilit(0))).unwrap());
        assert!(
            matches!(t.assert(Literal::positive(cmp_term("<", ivar("x"), ilit(1))).unwrap()),
                     AssertResult::Conflict { .. })
                || matches!(t.check(), CheckResult::Unsat { .. }),
            "no integer lies strictly between 0 and 1"
        );
        let mut t = LinArith::lra();
        t.assert(Literal::positive(cmp_term(">", ivar("x"), ilit(0))).unwrap());
        let r = t.assert(Literal::positive(cmp_term("<", ivar("x"), ilit(1))).unwrap());
        assert!(!matches!(r, AssertResult::Conflict { .. }), "0.5 lies between 0 and 1");
        assert!(!matches!(t.check(), CheckResult::Unsat { .. }), "and `check` must agree");
    }

    /// `x > i128::MAX ∧ x < 0` is unsat. The integer tightening used to
    /// compute `MAX + 1`, which wrapped to `i128::MIN`, storing `x ≥ MIN` —
    /// a bound that refutes nothing — and the engine reported a false `sat`
    /// (masked until c693f9d only because LRA's non-tightening store happened
    /// to also see the atom). The strict form `(MAX, strict)` refutes it.
    #[test]
    fn a_strict_bound_at_the_i128_boundary_does_not_wrap() {
        let mut t = LinArith::lia();
        t.assert(Literal::positive(cmp_term(">", ivar("x"), ilit(i128::MAX))).unwrap());
        let r = t.assert(Literal::positive(cmp_term("<", ivar("x"), ilit(0))).unwrap());
        assert!(
            matches!(r, AssertResult::Conflict { .. }) || matches!(t.check(), CheckResult::Unsat { .. }),
            "x > MAX and x < 0 must conflict"
        );
        let mut t = LinArith::lia();
        t.assert(Literal::positive(cmp_term("<", ivar("x"), ilit(i128::MIN))).unwrap());
        let r = t.assert(Literal::positive(cmp_term(">", ivar("x"), ilit(0))).unwrap());
        assert!(
            matches!(r, AssertResult::Conflict { .. }) || matches!(t.check(), CheckResult::Unsat { .. }),
            "x < MIN and x > 0 must conflict"
        );
    }

    /// `x + y ≤ 1 ∧ y ≥ -(2^127-1) ∧ x ≥ 0` is SATISFIABLE (x = y = 0). The
    /// two-var propagation used to derive `x ≤ 1 - (-(2^127-1))`, which
    /// wrapped to `i128::MIN`, and the false bound closed it as `unsat`. The
    /// derivation must be dropped, and dropping arms the backstop.
    #[test]
    fn an_overflowing_two_var_derivation_is_dropped_not_wrapped() {
        let mut t = LinArith::lia();
        t.assert(Literal::positive(cmp_term("<=", iadd(ivar("x"), ivar("y")), ilit(1))).unwrap());
        t.assert(Literal::positive(cmp_term(">=", ivar("y"), ilit(-(i128::MAX)))).unwrap());
        let r = t.assert(Literal::positive(cmp_term(">=", ivar("x"), ilit(0))).unwrap());
        assert!(!matches!(r, AssertResult::Conflict { .. }), "{r:?}");
        assert!(!matches!(t.check(), CheckResult::Unsat { .. }), "satisfiable: x = y = 0");
        assert!(t.incomplete.is_some(), "a dropped derivation must arm the backstop");
    }

    /// The same at the boundary for Fourier–Motzkin: `a.k + b.k` leaving
    /// `i128` must not produce a bound.
    #[test]
    fn an_overflowing_fm_sum_is_dropped_not_wrapped() {
        let mut t = LinArith::lia();
        // x - y <= MAX ; y - z <= MAX  ⇒ FM would derive x - z <= 2·MAX (overflow)
        t.assert(Literal::positive(diff_le_term("x", "y", i128::MAX)).unwrap());
        t.assert(Literal::positive(diff_le_term("y", "z", i128::MAX)).unwrap());
        // z - x <= -1 closes a cycle; with a wrapped sum the "cycle" would look infeasible
        t.assert(Literal::positive(diff_le_term("z", "x", -1)).unwrap());
        // Satisfiable? x - y ≤ MAX, y - z ≤ MAX, z ≤ x - 1: take z = 0, x = 1, y = 0.
        assert!(!matches!(t.check(), CheckResult::Unsat { .. }), "satisfiable, must not refute");
    }

    /// A decimal PARSES as a rational but is not REPRESENTABLE in the `i128`
    /// bound store. Treating "parses" as "representable" disarmed the drop
    /// backstop, and an unsatisfiable ground atom came back a confident `Sat`.
    #[test]
    fn a_decimal_the_store_cannot_hold_still_arms_the_backstop() {
        // Both operands at Real — the SMT-LIB converter unifies the sorts
        // before the atom reaches a theory (`(= -1 4.25)` arrives with the
        // numeral re-sorted).
        let real = Type::const_("Real", Kind::Type);
        let dec = Term::const_("4.25", real.clone());
        let minus_one = Term::const_("-1", real.clone());
        let rel = Type::fun(real.clone(), Type::fun(real.clone(), Type::bool_()).unwrap()).unwrap();

        // `-1 = 4.25` is false; LinArith cannot represent it, so it must not be
        // dropped silently.
        let mut t = LinArith::lra();
        let eq = Term::mk_eq(minus_one.clone(), dec.clone()).unwrap();
        let r = t.assert(Literal::positive(eq).unwrap());
        assert!(matches!(r, AssertResult::Ignored), "{r:?}");
        assert!(t.incomplete.is_some(), "a dropped decimal atom must arm the backstop");

        // A DISEQUALITY too — the polite combination exempts equality-shaped
        // atoms from its own `uninterpreted` backstop (UF is supposed to reason
        // about them), so this predicate is their ONLY guard. That exemption is
        // why the equality above was a live false `sat` while a comparison of
        // the same shape stayed `unknown`: a dropped comparison still arms
        // polite's backstop, a dropped equality arms nothing.
        let mut t = LinArith::lra();
        let ne = Term::mk_eq(minus_one, dec).unwrap();
        let r = t.assert(Literal::negative(ne).unwrap());
        assert!(matches!(r, AssertResult::Ignored), "{r:?}");
        assert!(t.incomplete.is_some(), "a dropped decimal disequality must arm too");
        let _ = rel;
    }

    fn iapp1(f: &str, a: Term) -> Term {
        Term::app(Term::const_(f, Type::fun(int_ty(), int_ty()).unwrap()), a).unwrap()
    }
    fn iapp2(f: &str, a: Term, b: Term) -> Term {
        let ty = Type::fun(int_ty(), Type::fun(int_ty(), int_ty()).unwrap()).unwrap();
        Term::app(Term::app(Term::const_(f, ty), a).unwrap(), b).unwrap()
    }

    /// `abs`, `div` and `mod` reach the engine looking interpreted — both faces
    /// emit those heads — but no theory implemented them, so `abs(5) = 5` was a
    /// dropped atom answered `sat`. Ground applications now fold, with SMT-LIB's
    /// EUCLIDEAN convention: `mod` is never negative.
    #[test]
    fn ground_abs_div_and_mod_fold() {
        let cases: [(Term, i128); 6] = [
            (iapp1("abs", ilit(5)), 5),
            (iapp1("abs", ilit(-5)), 5),
            (iapp2("div", ilit(7), ilit(2)), 3),
            (iapp2("mod", ilit(7), ilit(2)), 1),
            (iapp2("div", ilit(-7), ilit(2)), -4),
            (iapp2("mod", ilit(-7), ilit(2)), 1),
        ];
        for (t, want) in cases {
            let (m, k) = LinArith::linearize(&t).unwrap_or_else(|| panic!("must fold: {t}"));
            assert!(m.is_empty(), "{t}");
            assert_eq!(k, want, "{t}");
        }
    }

    /// Division by zero is UNSPECIFIED in SMT-LIB, so it must not fold — and
    /// then, being dropped, it must arm the backstop.
    #[test]
    fn division_by_zero_is_not_folded_and_arms() {
        let t = iapp2("div", ilit(7), ilit(0));
        assert!(LinArith::linearize(&t).is_none(), "must not fold");
        let mut th = LinArith::lia();
        let atom = Term::mk_eq(t, ilit(0)).unwrap();
        let r = th.assert(Literal::positive(atom).unwrap());
        assert!(matches!(r, AssertResult::Ignored), "{r:?}");
        assert!(th.incomplete.is_some(), "a dropped `div`-by-zero must arm");
    }

    /// A SYMBOLIC application of the same heads cannot be folded, so it must
    /// arm rather than be dropped into a confident answer.
    ///
    /// Stated on EQUALITIES, because those are the atoms that need this arm:
    /// the polite combination exempts equality-shaped atoms from its own
    /// `uninterpreted` backstop (UF is supposed to reason about them), so for
    /// an equality this theory's arming is the only guard. A dropped
    /// COMPARISON still arms polite's.
    #[test]
    fn a_symbolic_unimplemented_head_arms_the_backstop() {
        for t in [iapp1("abs", ivar("x")), iapp2("mod", ivar("x"), ilit(2))] {
            let mut th = LinArith::lia();
            let atom = Term::mk_eq(t.clone(), ilit(0)).unwrap();
            let r = th.assert(Literal::positive(atom).unwrap());
            assert!(matches!(r, AssertResult::Ignored), "{t}: {r:?}");
            assert!(th.incomplete.is_some(), "{t}: a symbolic interpreted head must arm");
        }
    }

    /// The ground/symbolic asymmetry that read as a working feature: `2 * 3`
    /// folds, but `x * y` under pinning hypotheses was dropped unarmed and the
    /// engine answered a countermodel to `x = 2 ∧ y = 3 ⊢ x * y = 6`.
    #[test]
    fn a_nonlinear_product_arms_the_backstop() {
        let mut th = LinArith::lia();
        let prod = imul(ivar("x"), ivar("y"));
        let r = th.assert(Literal::positive(Term::mk_eq(prod, ilit(6)).unwrap()).unwrap());
        assert!(matches!(r, AssertResult::Ignored), "{r:?}");
        assert!(th.incomplete.is_some(), "a nonlinear product must arm");
        // The ground product is untouched — it never reaches the drop point.
        assert_eq!(LinArith::linearize(&imul(ilit(2), ilit(3))).unwrap().1, 6);
    }

    fn real_ty_() -> Type { Type::const_("Real", Kind::Type) }
    fn to_real_of(v: &str) -> Term {
        let f = Term::const_("to_real", Type::fun(int_ty(), real_ty_()).unwrap());
        Term::app(f, Term::var(v, int_ty())).unwrap()
    }
    fn rcmp(op: &str, a: Term, b: Term) -> Term {
        let ty = Type::fun(real_ty_(), Type::fun(real_ty_(), Type::bool_()).unwrap()).unwrap();
        Term::app(Term::app(Term::const_(op, ty), a).unwrap(), b).unwrap()
    }
    fn rlit(s: &str) -> Term { Term::const_(s, real_ty_()) }

    /// The Galois adjoints, all four directions: `ι(n) ≤ r ⇔ n ≤ ⌊r⌋` and
    /// `r ≤ ι(n) ⇔ ⌈r⌉ ≤ n`, with the strict relations tightening by one at an
    /// INTEGRAL `r` only. The ±1 is handed to `record_bound` as strictness
    /// rather than computed in the transport, so it goes through the checked
    /// tightening instead of wrapping at the `i128` boundary.
    #[test]
    fn the_to_real_transport_rounds_by_the_adjoints() {
        // Each row: the to_real bound, then an integer bound that CONTRADICTS it.
        let contradictions: [(&str, &str, &str, i128); 6] = [
            ("<", "4.0", ">=", 4),
            ("<=", "4.0", ">=", 5),
            (">", "4.0", "<=", 4),
            (">=", "4.0", "<=", 3),
            ("<", "4.5", ">=", 5),
            (">", "4.5", "<=", 4),
        ];
        for (rop, r, iop, k) in contradictions {
            let mut t = LinArith::lia();
            t.assert(Literal::positive(rcmp(rop, to_real_of("n"), rlit(r))).unwrap());
            let second = t.assert(Literal::positive(cmp_term(iop, ivar("n"), ilit(k))).unwrap());
            let closed = matches!(second, AssertResult::Conflict { .. })
                || matches!(t.check(), CheckResult::Unsat { .. });
            assert!(closed, "to_real(n) {rop} {r} with n {iop} {k} must conflict");
        }
        // And it must not OVER-tighten: the satisfiable neighbours stay open.
        let consistent: [(&str, &str, &str, i128); 3] = [
            ("<", "4.0", "<=", 3),
            (">", "4.5", ">=", 5),
            (">=", "4.0", ">=", 4),
        ];
        for (rop, r, iop, k) in consistent {
            let mut t = LinArith::lia();
            t.assert(Literal::positive(rcmp(rop, to_real_of("n"), rlit(r))).unwrap());
            let second = t.assert(Literal::positive(cmp_term(iop, ivar("n"), ilit(k))).unwrap());
            assert!(!matches!(second, AssertResult::Conflict { .. }), "{rop} {r} / {iop} {k}");
            assert!(!matches!(t.check(), CheckResult::Unsat { .. }), "{rop} {r} / {iop} {k}");
        }
    }

    /// The coercion is recognised by its SORTS, not by the head's spelling. A
    /// same-named symbol at another type must not be transported as if it were
    /// an `Int → Real` coercion.
    #[test]
    fn the_coercion_is_matched_by_sort_not_by_name() {
        // `to_real : Real -> Real` applied to a Real variable is not it.
        let f = Term::const_("to_real", Type::fun(real_ty_(), real_ty_()).unwrap());
        let bogus = Term::app(f, Term::var("v", real_ty_())).unwrap();
        let mut t = LinArith::lra();
        let r = t.assert(Literal::positive(rcmp("<=", bogus, rlit("4.0"))).unwrap());
        assert!(!matches!(r, AssertResult::Conflict { .. }));
        // The genuine coercion still is.
        let mut t = LinArith::lia();
        let r = t.assert(Literal::positive(rcmp("<=", to_real_of("n"), rlit("4.0"))).unwrap());
        assert!(matches!(r, AssertResult::Accepted), "{r:?}");
    }

    /// A shape this does not understand must be left alone rather than
    /// rewritten into something else.
    #[test]
    fn canonical_linear_declines_non_linear_shapes() {
        let n = Term::var("n", int_ty());
        let m = Term::var("m", int_ty());
        // variable · variable is not linear
        let nm = Term::app(
            Term::app(super::int_op("*", &int_ty()), n.clone()).unwrap(),
            m.clone(),
        )
        .unwrap();
        assert_eq!(super::canonical_linear(&nm), None);
        // an uninterpreted application is not linear
        let f = Term::var("f", Type::fun(int_ty(), int_ty()).unwrap());
        assert_eq!(super::canonical_linear(&Term::app(f, n).unwrap()), None);
    }

    fn canon_atoms(t: &Term) -> Option<Term> {
        super::canonical_linear_int_atoms(t, &mut |a: &Term| a.clone())
    }

    /// Non-arithmetic integer sub-terms are atoms: `f(n) + 0`, `0 + f(n)` and
    /// `1 * f(n)` are one term, `f(n) - f(n)` is `0`.
    #[test]
    fn canonical_linear_int_atoms_treats_applications_as_atoms() {
        let n = Term::var("n", int_ty());
        let f = Term::var("f", Type::fun(int_ty(), int_ty()).unwrap());
        let fnn = Term::app(f, n).unwrap();
        let zero = Term::const_("0", int_ty());
        let one = Term::const_("1", int_ty());
        let a = canon_atoms(&binop("+", fnn.clone(), zero.clone())).unwrap();
        assert_eq!(a, fnn);
        assert_eq!(canon_atoms(&binop("+", zero.clone(), fnn.clone())).unwrap(), fnn);
        assert_eq!(canon_atoms(&binop("*", one, fnn.clone())).unwrap(), fnn);
        assert_eq!(
            canon_atoms(&binop("-", fnn.clone(), fnn.clone())).unwrap(),
            Term::const_("int:0", int_ty())
        );
        // A bare application is not an arithmetic head: left to the caller.
        assert_eq!(canon_atoms(&fnn), None);
    }

    /// Distinct atoms stay distinct, and a non-linear product is one atom.
    #[test]
    fn canonical_linear_int_atoms_keeps_distinct_atoms_apart() {
        let n = Term::var("n", int_ty());
        let m = Term::var("m", int_ty());
        let f = Term::var("f", Type::fun(int_ty(), int_ty()).unwrap());
        let g = Term::var("g", Type::fun(int_ty(), int_ty()).unwrap());
        let fnn = Term::app(f, n.clone()).unwrap();
        let gn = Term::app(g, n.clone()).unwrap();
        let zero = Term::const_("0", int_ty());
        assert_ne!(
            canon_atoms(&binop("+", fnn.clone(), zero.clone())),
            canon_atoms(&binop("+", gn, zero.clone()))
        );
        let nm = binop("*", n.clone(), m.clone());
        assert_eq!(canon_atoms(&binop("+", nm.clone(), zero)).unwrap(), nm);
        // `f(n) + f(n)` is `2 * f(n)`, not `f(n)`.
        let two_f = canon_atoms(&binop("+", fnn.clone(), fnn.clone())).unwrap();
        assert_ne!(two_f, fnn);
        assert_eq!(
            two_f,
            binop("*", Term::const_("int:2", int_ty()), fnn)
        );
    }

    /// A `Var` and a `Const` that print alike must not be merged.
    #[test]
    fn canonical_linear_int_atoms_refuses_key_collisions() {
        let xv = Term::var("x", int_ty());
        let xc = Term::const_("x", int_ty());
        assert_eq!(canon_atoms(&binop("+", xv, xc)), None);
    }

    #[test]
    fn fourier_motzkin_two_var_unsat() {
        // x + y ≤ 5, x ≥ 3, y ≥ 3 → unsat (3 + 3 = 6 > 5)
        let mut t = LinArith::lia();
        t.assert(Literal::positive(ge_term("x", 3)).unwrap());
        t.assert(Literal::positive(ge_term("y", 3)).unwrap());
        t.assert(Literal::positive(sum_le_term("x", "y", 5)).unwrap());
        assert!(matches!(t.check(), CheckResult::Unsat { .. }));
    }

    #[test]
    fn fourier_motzkin_two_var_consistent_is_sat() {
        // x + y ≤ 10, x ≥ 0, y ≥ 0 → sat
        let mut t = LinArith::lia();
        t.assert(Literal::positive(ge_term("x", 0)).unwrap());
        t.assert(Literal::positive(ge_term("y", 0)).unwrap());
        t.assert(Literal::positive(sum_le_term("x", "y", 10)).unwrap());
        assert!(matches!(t.check(), CheckResult::Sat));
    }

    #[test]
    fn push_pop_restores_bounds() {
        let mut t = LinArith::lia();
        t.assert(Literal::positive(ge_term("x", 0)).unwrap());
        t.push();
        let r = t.assert(Literal::positive(le_term("x", -5)).unwrap());
        assert!(matches!(r, AssertResult::Conflict { .. }));
        t.pop(1);
        assert!(matches!(t.check(), CheckResult::Sat));
    }

    // === Fourier-Motzkin extensions: subtraction, bare pair, chain ===

    fn diff_le_term(x_name: &str, y_name: &str, k: i128) -> Term {
        // (<= (- x y) k)
        let op_ty = Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap()).unwrap();
        let minus_ty = Type::fun(int_ty(), Type::fun(int_ty(), int_ty()).unwrap()).unwrap();
        let minus = Term::const_("-", minus_ty);
        let le = Term::const_("<=", op_ty);
        let x = Term::var(x_name, int_ty());
        let y = Term::var(y_name, int_ty());
        let diff = Term::app(Term::app(minus, x).unwrap(), y).unwrap();
        let k_lit = Term::const_(&format!("int:{k}"), int_ty());
        Term::app(Term::app(le, diff).unwrap(), k_lit).unwrap()
    }

    #[test]
    fn fm_subtraction_form_drives_bounds() {
        // x - y ≤ 0  ≡  x ≤ y. With y ≤ 5, derive x ≤ 5.
        // Then assert x ≥ 6 → conflict.
        let mut t = LinArith::lia();
        t.assert(Literal::positive(le_term("y", 5)).unwrap());
        t.assert(Literal::positive(diff_le_term("x", "y", 0)).unwrap());
        t.assert(Literal::positive(ge_term("x", 6)).unwrap());
        assert!(matches!(t.check(), CheckResult::Unsat { .. }));
    }

    #[test]
    fn fm_chain_three_variable_unsat() {
        // x ≤ y, y ≤ z, z ≤ x - 1   →   unsat via FM cross-pair
        let mut t = LinArith::lia();
        // Encode each as `a - b ≤ 0` (or 0 / -1).
        t.assert(Literal::positive(diff_le_term("x", "y", 0)).unwrap());
        t.assert(Literal::positive(diff_le_term("y", "z", 0)).unwrap());
        t.assert(Literal::positive(diff_le_term("z", "x", -1)).unwrap());
        let verdict = t.check();
        assert!(
            matches!(verdict, CheckResult::Unsat { .. }),
            "expected Unsat from FM chain elimination, got {verdict:?}"
        );
    }

    #[test]
    fn fm_chain_consistent_three_variable_is_sat() {
        // x ≤ y, y ≤ z, plus x ≥ 0, z ≤ 10  →  sat.
        let mut t = LinArith::lia();
        t.assert(Literal::positive(diff_le_term("x", "y", 0)).unwrap());
        t.assert(Literal::positive(diff_le_term("y", "z", 0)).unwrap());
        t.assert(Literal::positive(ge_term("x", 0)).unwrap());
        t.assert(Literal::positive(le_term("z", 10)).unwrap());
        assert!(matches!(t.check(), CheckResult::Sat));
    }

    // === v0.19 C.2 introspection API ===

    #[test]
    fn tight_bounds_reports_recorded_pair() {
        let mut t = LinArith::lia();
        t.assert(Literal::positive(ge_term("x", 5)).unwrap());
        t.assert(Literal::positive(le_term("x", 10)).unwrap());
        let (lo, up) = t.tight_bounds("x");
        assert_eq!(lo, Some(5));
        assert_eq!(up, Some(10));
    }

    #[test]
    fn tight_bounds_returns_none_for_unbounded_var() {
        let t = LinArith::lia();
        assert_eq!(t.tight_bounds("nothing_here"), (None, None));
    }

    #[test]
    fn tight_bounds_strict_preserves_lia_strictness() {
        let mut t = LinArith::lia();
        // x > 5 in LIA tightens to x ≥ 6 (strict=false because
        // integer semantics promote it).
        let op_ty =
            Type::fun(int_ty(), Type::fun(int_ty(), Type::bool_()).unwrap())
                .unwrap();
        let gt = Term::const_(">", op_ty);
        let x = Term::var("x", int_ty());
        let five = Term::const_("int:5", int_ty());
        let gt_x_5 = Term::app(Term::app(gt, x).unwrap(), five).unwrap();
        t.assert(Literal::positive(gt_x_5).unwrap());
        let (lo, _up) = t.tight_bounds_strict("x");
        assert_eq!(lo, Some((6, false)));
    }

    #[test]
    fn two_var_count_grows_with_diff_assertions() {
        let mut t = LinArith::lia();
        assert_eq!(t.two_var_count(), 0);
        t.assert(Literal::positive(diff_le_term("x", "y", 0)).unwrap());
        assert!(t.two_var_count() >= 1);
    }

    #[test]
    fn bound_variables_lists_each_touched_var() {
        let mut t = LinArith::lia();
        t.assert(Literal::positive(ge_term("x", 0)).unwrap());
        t.assert(Literal::positive(le_term("y", 100)).unwrap());
        let vars: std::collections::BTreeSet<String> = t
            .bound_variables()
            .map(|s| s.to_string())
            .collect();
        assert!(vars.contains("x"));
        assert!(vars.contains("y"));
    }
}
