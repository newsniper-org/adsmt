//! `lu-smt` — command-line driver for adsmt.
//!
//! Routes SMT-LIB v2 expressions through [`adsmt_parser_smtlib2::convert_expr`]
//! into the engine's CNF + DPLL(T) layer. The dispatcher honours every
//! command shape `adsmt-parser` produces; commands with no semantic
//! effect on the engine (`set-info`, `get-info`, …) are accepted per
//! spec, and commands the engine cannot yet answer (`get-model`,
//! `get-unsat-core`) return the SMT-LIB success value for the verdict
//! they ran against (an empty list / object) so downstream scripts
//! see well-formed output.
//!
//! ## Commands
//!
//! | Surface                            | Behaviour                                      |
//! |------------------------------------|------------------------------------------------|
//! | `set-logic LOGIC`                  | Validates against the supported-logic table     |
//! | `set-option :KEY VALUE`            | Recognised options recorded; unknown silently OK (per SMT-LIB spec) |
//! | `set-info :KEY VALUE`              | Silently accepted (informational, per spec)     |
//! | `declare-sort NAME ARITY`          | Registered in the sort table                    |
//! | `declare-datatype NAME (CTORS)`    | Registered as a `finite_enum` datatype           |
//! | `declare-const NAME SORT`          | Registered, sort resolved against the sort table |
//! | `declare-fun NAME PARAMS RESULT`   | Registered (signature only)                     |
//! | `define-fun NAME PARAMS R BODY`    | Body recorded for inlining                      |
//! | `assert E`                         | Converted to `Term`, asserted in the engine      |
//! | `check-sat`                        | Engine verdict; cert cached                     |
//! | `check-sat-assuming (L*)`          | Push + assert literals + check + pop            |
//! | `get-proof`                        | Cached cert in S-expression form                |
//! | `get-model`                        | SMT-LIB model from the engine's `Model`         |
//! | `get-unsat-core`                   | SMT-LIB unsat-core from the engine's `UnsatCore` |
//! | `push N` / `pop N`                 | Scope stack                                     |
//! | `reset` / `reset-assertions`       | Clear engine + sort table                       |
//! | `exit`                             | Terminate                                       |
//!
//! ## Exit codes
//!
//! Follows `CERT_POLICY.md` § "Exit code semantics" + the SMT-LIB v2.6
//! convention extension for the `abductive` verdict:
//!
//! | Code | Verdict / event              |
//! |------|------------------------------|
//! | 0    | `sat`                        |
//! | 1    | `unsat`                      |
//! | 2    | `unknown`                    |
//! | 3    | `abductive`                  |
//! | 10   | parse error                  |
//! | 11   | convert error under `--strict-commands`, or a REFUSED `--aot-bake` |
//! | 12   | config / IO error            |
//! | 13   | unknown command (Raw) with `--strict-commands` set |
//!
//! Code 11 no longer means "a command failed to convert". In the default mode
//! such a command is skipped, the session is marked `degraded`, the verdict
//! degrades to `unknown` and the process exits 2 — a row that emits no line is
//! indistinguishable from one that was never run. 11 survives in two places:
//! `--strict-commands`, which opts out of that leniency, and `--aot-bake`,
//! which REFUSES to write a bank from a degraded session.

use std::collections::HashMap;
use std::process::ExitCode;

use clap::Parser as ClapParser;

use adsmt_abduce::rank::RankedCandidate;
use adsmt_core::{Term, TermInner, Type};
use adsmt_engine::{SatResult, Solver};
use adsmt_parser_smtlib2::sexpr::{Position, SExpr};
use adsmt_parser_smtlib2::smtlib::Command;
use adsmt_parser_smtlib2::{convert_expr, parse_smtlib_positioned, ConvertError, SymbolTable};

/// Wire encoding for `--emit-cert` / `--emit-cert-dir`.
#[derive(Clone, Copy, Debug, clap::ValueEnum)]
enum CertFormat {
    /// Compact binary CBOR (the adsmt-emit emitters' default wire).
    Cbor,
    /// Human-readable JSON.
    Json,
}

impl CertFormat {
    fn wire(self) -> adsmt_emit_contract::Wire {
        match self {
            CertFormat::Cbor => adsmt_emit_contract::Wire::Cbor,
            CertFormat::Json => adsmt_emit_contract::Wire::Json,
        }
    }
}

/// `(check-sat)` output mode (P1, the lu-kb-successor 5-level surface).
#[derive(Clone, Copy, Debug, Default, clap::ValueEnum)]
enum OutputModeArg {
    /// Collapse to `sat`/`unsat`/`unknown` (z3-compatible default; the exit-code
    /// ABI verdict). Byte-identical to the historical lu-smt output.
    #[default]
    Z3,
    /// Surface the OxiZ delegation's un-collapsed 5-level verdict
    /// (`definite-sat`/`possibly-sat`/`unknown`/`possibly-unsat`/`definite-unsat`)
    /// at `(check-sat)`. The exit code stays the collapsed value (frozen ABI).
    Full,
}

/// Whether `--output-mode full` is active — set once from the CLI in `main`. The
/// OxiZ delegation reads it to request `OutputMode::Full` and to print the
/// 5-level token. (A process-wide flag avoids threading `full` through the four
/// delegation entry points + their abduce callers.)
static OXIZ_OUTPUT_FULL: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn oxiz_output_full() -> bool {
    OXIZ_OUTPUT_FULL.load(std::sync::atomic::Ordering::Relaxed)
}

/// A fresh OxiZ delegation `Context`, in `OutputMode::Full` when
/// `--output-mode full` is armed (so `(check-sat)` emits the 5-level token the
/// delegation surfaces). z3-compat leaves it at the default.
#[cfg(feature = "oxiz")]
fn oxiz_ctx() -> oxiz_solver::Context {
    let mut ctx = oxiz_solver::Context::new();
    if oxiz_output_full() {
        ctx.set_output_mode(oxiz_solver::OutputMode::Full);
    }
    ctx
}

std::thread_local! {
    /// The raw un-collapsed verdict token of the most recent OxiZ delegation
    /// (`oxiz_pick_last`), read+cleared by the `(check-sat)` print site when
    /// `--output-mode full`. `None` after a native-only verdict.
    static LAST_FULL_TOKEN: core::cell::RefCell<Option<String>> = const { core::cell::RefCell::new(None) };
}

#[derive(ClapParser)]
#[command(name = "lu-smt", version)]
struct Cli {
    /// SMT-LIB script path. Reads stdin when omitted.
    input: Option<String>,
    /// After every `check-sat`, also write the post-solve
    /// dead-pattern audit (`adsmt_lints::audit_to_json`) for the
    /// resulting cert to stderr. Useful for IDE consumers that
    /// pipe `lu-smt --audit-json` through their own JSON
    /// post-processor.
    #[arg(long)]
    audit_json: bool,
    /// `(check-sat)` output mode: `z3` (default — collapsed sat/unsat/unknown,
    /// the exit-code ABI) or `full` (the OxiZ delegation's un-collapsed 5-level
    /// verdict: definite-sat / possibly-sat / unknown / possibly-unsat /
    /// definite-unsat). The exit code stays the collapsed value in both modes.
    #[arg(long, value_enum, default_value_t = OutputModeArg::Z3)]
    output_mode: OutputModeArg,
    /// Write the proof certificate of each `unsat` `(check-sat)` to
    /// this path (last one wins), in the wire format the adsmt-emit
    /// emitters read. The certificate is the canonical
    /// `adsmt-cert::Certificate`; pair with `--emit-cert-format`.
    #[arg(long, value_name = "PATH")]
    emit_cert: Option<String>,
    /// Like `--emit-cert`, but write one file per `unsat`
    /// `(check-sat)` as `<DIR>/<seq>.cert.<ext>` (the verus-fork
    /// `ADSMT_CERT_DIR` hook target).
    #[arg(long, value_name = "DIR")]
    emit_cert_dir: Option<String>,
    /// Encoding for `--emit-cert` / `--emit-cert-dir`. `cbor` (the
    /// default, the emitters' default wire) is compact; `json` is
    /// human-readable.
    #[arg(long, value_enum, default_value_t = CertFormat::Cbor)]
    emit_cert_format: CertFormat,
    /// Reject unrecognised SMT-LIB commands instead of warning +
    /// continuing. Maps to exit code 13 when a `Raw` command is
    /// encountered.
    #[arg(long)]
    strict_commands: bool,
    /// Enable the advisory **unsoundness/vacuity linter** (an observer behind
    /// the firewall — it never changes a verdict). Equivalent to
    /// `(set-option :lint true)` at startup. On a discharged obligation it notes
    /// when the proof is VACUOUS (the in-scope assumptions are themselves
    /// unsatisfiable — a false precondition / `requires false`). Findings go to
    /// stderr as a human line + a versioned `lint-json:` document. Default off,
    /// so the un-opted solver path is byte-identical.
    #[arg(long)]
    lint: bool,
    /// Reject implicit `Bool` auto-declaration in `assert` bodies.
    /// Spec-strict mode requires explicit `declare-const`; without
    /// this flag, lu-smt's permissive default registers any unknown
    /// bare symbol as a fresh `Bool` atom for backwards compatibility
    /// with the v0.x convenience.
    #[arg(long)]
    no_autodeclare: bool,
    /// §3.4 GF(2) Gröbner-basis plugin: run one F4 pass every `N`-th
    /// theory-check round.  `0` (the default) disables the periodic
    /// pass.  Equivalent to `(set-option :finite-field-periodic N)`
    /// at the start of the session.
    #[arg(long, default_value_t = 0)]
    finite_field_periodic: usize,
    /// §3.4 GF(2) Gröbner-basis plugin: run one final F4 pass before
    /// returning `Unknown` so an `1 ∈ basis` certificate replaces the
    /// CDCL deadline-cancel verdict with a real Unsat.  Equivalent
    /// to `(set-option :finite-field-budget-exhaustion true)` at the
    /// start of the session.  Disabled by default.
    #[arg(long)]
    finite_field_budget_exhaustion: bool,
    /// §3.1.B AOT bake mode.  When set, lu-smt parses the input
    /// SMT-LIB script for `(assert …)` records (and their optional
    /// `(! body :qid …)` annotations), writes the result as a
    /// `.luart` v0 artifact to the path given by `--aot-output`, and
    /// exits without running `(check-sat)`.  Other commands
    /// (`set-logic`, `declare-*`, `define-*`, `push` / `pop`) are
    /// honoured for their side effects on the symbol table but
    /// produce no verdict output.
    ///
    /// The bake REFUSES (exit 11, nothing written) when a command was
    /// skipped natively: the bank would then hold a SUBSET of the
    /// prelude while carrying the full prelude's SHA-256, and a
    /// session loading it answers `sat` over the smaller theory with
    /// nothing marking it.
    #[arg(long)]
    aot_bake: bool,
    /// `--aot-bake` output path.  Required when `--aot-bake` is set;
    /// rejected otherwise.  Per the verus-fork ack §8.2 of the
    /// `§3.1` counter-proposal, the vargo-side cache location is
    /// `target-verus/{debug,release}/aot/prelude-<sha>-<lu_smt_version>.luart`,
    /// but lu-smt itself does not impose any naming convention —
    /// any writable path works.
    #[arg(long)]
    aot_output: Option<String>,
    /// Optional SHA-256 of the prelude text to record in the
    /// `.luart` header, hex-encoded.  Defaults to a SHA-256 computed
    /// from the actual input bytes lu-smt parsed.  Use the override
    /// when the caller (e.g. vargo) has the prelude text in memory
    /// and wants to commit to a specific hash before staging the
    /// bake input.
    #[arg(long)]
    aot_sha: Option<String>,
    /// §3.1.D AOT load.  Pre-asserts the prelude carried by the
    /// `.luart` artifact at `<PATH>` before reading the regular
    /// SMT-LIB input.  Each prelude assertion routes through
    /// `Solver::with_aot_prelude`'s hash-cons re-intern so it
    /// shares `Arc<TermInner>` identity with anything the
    /// per-query input rebuilds structurally.  Mutually
    /// exclusive with `--aot-bake`.
    #[arg(long)]
    aot_load: Option<String>,
    /// §3.5.B composable extension to `--aot-bake`: also writes
    /// the v1 CDCL section (post-flatten clause vec + initial
    /// BCP trail + two-watched index + VSIDS + phase-save) to
    /// the `.luart` artifact.  The v1 header carries a SHA-256
    /// of the lu-smt binary so reloading detects silent
    /// tooling-drift the source-level `flatten_version` knob
    /// misses.  Requires `--aot-bake`; mutually exclusive with
    /// `--aot-load`.
    #[arg(long)]
    aot_include_cdcl: bool,
    /// §3.5.G — emit a `.lutrace` artefact at `<PATH>` once the
    /// session finishes: the recorded CDCL event stream (§3.5.F
    /// recorder hooks) plus the canonical GF(2) algebraic
    /// signature of the formula (§3.5.E,
    /// `Solver::jit_trace_signature`) that the replay consult
    /// matches against. Mutually exclusive with `--jit-trace-load`.
    /// #402 (delegation-era alignment): when the session's `unsat`
    /// came from a NON-native authority (OxiZ delegation / CAS) the
    /// recorded stream carries no terminal conflict, so the emit
    /// falls back to the slim exact-match shape; a DEGRADED session
    /// (a natively-skipped command) emits nothing — its signature
    /// under-represents the formula.
    #[arg(long)]
    jit_trace_emit: Option<String>,
    /// §3.5.J slim-trace (verdict-only) — emit a `.lutrace` at
    /// `<PATH>` carrying ONLY what the replay consult's exact-match
    /// route reads: the §3.5.E canonical signature + a synthetic
    /// terminal `[Restart, Conflict @ level 0]`. The intermediate
    /// `Decide`/`Propagate`/`Backjump` propagation stream — dead
    /// weight for the verdict short-circuit, but the bulk of a full
    /// trace — is dropped. Only emitted when the session verdict is a
    /// clean `unsat` (the only case the consult certifies); a non-Unsat
    /// session emits nothing. Verdict-equivalent to a full trace on the
    /// exact-match route, at a few hundred bytes instead of megabytes.
    /// No recorder is installed (no per-event capture cost). Mutually
    /// exclusive with `--jit-trace-emit` and `--jit-trace-load`.
    /// #402: a DELEGATED unsat is within the slim remit (it records the
    /// verdict, not native events — trust parity with the live
    /// delegation, whose cert Gap A already synthesizes); a DEGRADED
    /// session emits nothing (under-representative signature).
    #[arg(long)]
    jit_trace_emit_slim: Option<String>,
    /// §3.5.G — load a previously-emitted `.lutrace` artefact from
    /// `<PATH>` and consult it at every `(check-sat)` (when an
    /// `--aot-load` prelude is also active): on an exact §3.5.E
    /// signature match the recorded `unsat` short-circuits the
    /// solve, otherwise it falls through to the regular
    /// `check_sat_with_deadline` path. A slim trace
    /// (`--jit-trace-emit-slim`) loads through this same path.
    /// Mutually exclusive with `--jit-trace-emit`.
    #[arg(long)]
    jit_trace_load: Option<String>,
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    // P1: arm the OxiZ-delegation 5-level surface (read by the delegation + the
    // `(check-sat)` print site). z3-compat (default) leaves it off ⇒ byte-identical.
    if matches!(cli.output_mode, OutputModeArg::Full) {
        OXIZ_OUTPUT_FULL.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    let finite_field = if cli.finite_field_periodic > 0
        || cli.finite_field_budget_exhaustion
    {
        Some(adsmt_theory_finite_field::FiniteFieldConfig {
            periodic_interval: cli.finite_field_periodic,
            try_at_budget_exhaustion: cli.finite_field_budget_exhaustion,
        })
    } else {
        None
    };
    // `--aot-output` / `--aot-sha` are bake-only knobs.  Surfacing
    // the misuse here (rather than at bake-time) keeps the error
    // shape close to the user's input.
    if cli.aot_output.is_some() && !cli.aot_bake {
        eprintln!("lu-smt: --aot-output requires --aot-bake");
        return ExitCode::from(13);
    }
    if cli.aot_sha.is_some() && !cli.aot_bake {
        eprintln!("lu-smt: --aot-sha requires --aot-bake");
        return ExitCode::from(13);
    }
    if cli.aot_bake && cli.aot_output.is_none() {
        eprintln!("lu-smt: --aot-bake requires --aot-output <PATH>");
        return ExitCode::from(13);
    }
    if cli.aot_bake && cli.aot_load.is_some() {
        eprintln!("lu-smt: --aot-bake and --aot-load are mutually exclusive");
        return ExitCode::from(13);
    }
    // §3.5.B composable-flag rejection rules per the verus-fork
    // counter-ack §(e): `--aot-include-cdcl` is meaningful only
    // alongside `--aot-bake`, and cannot ride on the load side
    // (the loader auto-detects the v1 section if the artefact
    // carries one).  Both ill-formed combinations surface a
    // typed exit-code-12 error so vargo can catch the misuse
    // upfront.
    if cli.aot_include_cdcl && !cli.aot_bake {
        eprintln!("lu-smt: --aot-include-cdcl requires --aot-bake");
        return ExitCode::from(12);
    }
    if cli.aot_include_cdcl && cli.aot_load.is_some() {
        eprintln!(
            "lu-smt: --aot-include-cdcl and --aot-load are mutually exclusive",
        );
        return ExitCode::from(12);
    }
    if cli.jit_trace_emit.is_some() && cli.jit_trace_load.is_some() {
        eprintln!(
            "lu-smt: --jit-trace-emit and --jit-trace-load are mutually exclusive",
        );
        return ExitCode::from(12);
    }
    // §3.5.J slim-trace is an emit mode — mutually exclusive with the
    // full emit and with load (you can't emit while consuming).
    if cli.jit_trace_emit_slim.is_some()
        && (cli.jit_trace_emit.is_some() || cli.jit_trace_load.is_some())
    {
        eprintln!(
            "lu-smt: --jit-trace-emit-slim is mutually exclusive with \
             --jit-trace-emit and --jit-trace-load",
        );
        return ExitCode::from(12);
    }
    // §3.5.G load path: read the .lutrace bytes up front so a
    // corrupt artefact surfaces immediately rather than after
    // the regular session work runs.
    let jit_trace_loaded: Option<adsmt_jit::CdclTrace> =
        match cli.jit_trace_load.as_deref() {
            Some(path) => match load_jit_trace(path) {
                Ok(t) => Some(t),
                Err(code) => return ExitCode::from(code),
            },
            None => None,
        };
    // §3.1.D — load the prelude bank (if any) before the solver
    // sees its first per-query assertion.  Errors carry their own
    // exit-code mapping so vargo can distinguish a missing file
    // (12) from a corrupt artifact (15).
    let aot_prelude = match cli.aot_load.as_deref() {
        Some(path) => match load_aot_prelude(path) {
            Ok(p) => Some(p),
            Err(code) => return ExitCode::from(code),
        },
        None => None,
    };
    let mut driver = Driver::new(
        DriverConfig {
            strict_commands: cli.strict_commands,
            no_autodeclare: cli.no_autodeclare,
            finite_field,
            aot_bake: cli.aot_bake,
            emit_cert: cli.emit_cert.as_deref().map(std::path::PathBuf::from),
            emit_cert_dir: cli.emit_cert_dir.as_deref().map(std::path::PathBuf::from),
            emit_cert_wire: cli.emit_cert_format.wire(),
        },
        aot_prelude,
    );
    // `--lint` mirrors `(set-option :lint true)` at startup (a later set-option
    // can still flip it). Enables the advisory unsoundness/vacuity linter.
    driver.options.lint = cli.lint;
    // §3.5.D / verus-fork rc.18 retry (b') — install the
    // tracer on the live solver so every CDCL state
    // transition the engine walks through during the
    // session is recorded for the §3.5.G `.lutrace`
    // artefact.  Pre-rc.19 the `--jit-trace-emit` path only
    // wrote an empty file because the tracer was never
    // installed; the rc.17 hooks then `78284bc` engine
    // hooks had no `CdclTracer` to feed.
    if cli.jit_trace_emit.is_some() {
        driver.solver.start_jit_recording();
    }
    // §3.5.F — hand the loaded `.lutrace` to the live solver so
    // every `(check-sat)` consults the replay path before the full
    // search.  Mutually exclusive with `--jit-trace-emit` (validated
    // above), so this never collides with the recorder install.
    if let Some(trace) = jit_trace_loaded {
        driver.solver.set_loaded_jit_trace(trace);
    }
    let mut last = LastStatus::Sat;
    // Stash the input bytes for the bake-side SHA-256 computation
    // when `--aot-bake` was requested without an explicit `--aot-sha`
    // override.  In stdin mode we accumulate the bytes alongside
    // the streaming dispatcher (see `run_stdin_streaming`).
    let mut bake_input_source: Option<String> = None;
    // #402 — session-`degraded` (a command skipped natively), hoisted to main
    // scope so the `--jit-trace-emit[-slim]` sites below can refuse to record
    // a verdict under an under-representative clause-fold signature.
    let mut degraded = false;

    match cli.input.as_deref() {
        Some(path) => {
            // File-driven path: read the script in one shot and dispatch
            // every command in order.  Suits batch consumers (test
            // fixtures, IDE round-trips) where the input is bounded.
            let source = match std::fs::read_to_string(path) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("lu-smt: cannot read input: {e}");
                    return ExitCode::from(12);
                }
            };
            let commands = match parse_smtlib_positioned(&source) {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("lu-smt: parse error: {e}");
                    return ExitCode::from(10);
                }
            };
            // #397 — the delegation history at command `i` must stop at the
            // END of command `i`: `oxiz_fallback` replays `history` and takes
            // the LAST verdict, so a constant whole-file history answers every
            // earlier `(check-sat)` with the verdict of the file's LAST query
            // (verdict misattribution on multi-query files — a truly-`sat`
            // query 1 inherits a later query's `unsat`). The streaming path
            // already feeds the honest growing prefix; mirror it here. Prefix
            // boundaries come from the sexpr layer's byte offsets: command `i`
            // ends where command `i+1` starts (interleaved comments/whitespace
            // are inert in a replay).
            let prefix_ends: Vec<usize> =
                match adsmt_parser_smtlib2::sexpr::parse_sexprs_positioned(&source) {
                    Ok(offsets) => {
                        let mut ends: Vec<usize> =
                            offsets.iter().skip(1).map(|(_, off)| *off).collect();
                        ends.push(source.len());
                        ends
                    }
                    // Unreachable in practice: the same input parsed just above.
                    // Degrade to per-command whole-file history (the pre-#397
                    // behaviour) rather than dying.
                    Err(_) => vec![source.len(); commands.len()],
                };
            for (i, (cmd, pos)) in commands.into_iter().enumerate() {
                let history =
                    &source[..prefix_ends.get(i).copied().unwrap_or(source.len())];
                if let Some(code) = dispatch_one(
                    &mut driver,
                    &mut last,
                    &cli,
                    cmd,
                    pos,
                    history,
                    &mut degraded,
                    false, // file mode: per-command prefix history, stateless delegation
                ) {
                    return code;
                }
            }
            if cli.aot_bake {
                bake_input_source = Some(source);
            }
        }
        None => {
            // Streaming path: subprocess consumers (Verus's `SmtProcess`,
            // Lean4's `smt_abduce`) keep `stdin` open across an entire
            // session and rely on `(echo "<<DONE>>")` sentinels to delimit
            // response batches.  Buffering until EOF deadlocks both sides,
            // so we ship every top-level S-expression to the dispatcher
            // the moment its parens balance and flush `stdout` after each
            // dispatch so the parent sees the verdict immediately.
            match run_stdin_streaming(&mut driver, &mut last, &cli, &mut degraded) {
                Ok(maybe_source) => {
                    if cli.aot_bake {
                        bake_input_source = maybe_source;
                    }
                }
                Err(code) => return code,
            }
        }
    }
    if cli.aot_bake {
        let output = cli.aot_output.as_deref().expect(
            "--aot-output presence was validated before dispatch",
        );
        return match bake_to_path(
            &driver,
            &cli,
            output,
            bake_input_source.as_deref(),
            degraded,
        ) {
            Ok(()) => ExitCode::from(0),
            Err(code) => ExitCode::from(code),
        };
    }
    if let Some(path) = cli.jit_trace_emit.as_deref() {
        // §3.5.D / verus-fork rc.18 retry (b') — finalize
        // the tracer that was installed before the
        // dispatch loop ran.  Every CDCL state transition
        // the engine walked through during this session
        // sits in `tracer.events` (via the §1.3 v1
        // recorder hooks landed at `78284bc`).
        //
        // §3.5.E — stamp the canonical GF(2) algebraic
        // signature of the recorded formula
        // (`Solver::jit_trace_signature`) onto the trace
        // instead of the v0.x empty placeholder.  This is
        // the certificate the `--jit-trace-load` consult
        // checks (⟨recorded⟩ ⊆ ⟨live⟩) before trusting a
        // replayed Unsat — without it a loaded trace
        // consult-then-falls-through (sound, no speedup).
        // The signature is captured AFTER `take_jit_recording`
        // detaches the tracer, so the `&self` borrow is free.
        // If no tracer was ever installed (e.g.
        // `--jit-trace-emit` was set but the session never
        // ran a `(check-sat)`), fall back to the empty-trace
        // placeholder so the file-shape gate still holds.
        // rc.34.3 — the exact-match certificate is the canonical
        // clause-set DIGEST (32 bytes), not the megabyte GF(2) `basis`.
        // The full trace keeps its recorded event stream (the slim mode
        // drops it) but, like slim, carries the digest + an empty
        // signature.
        // #402 — DEGRADED gate (both emit flavors): a session where a command
        // was skipped natively has a clause-fold signature that
        // UNDER-represents the true formula — recording a verdict under it
        // could exact-match a future session that shares the visible clause
        // set but differs in the skipped construct, replaying an `unsat` the
        // other formula never earned (the rc.28 `had_opaque` lesson at the
        // `.lutrace` boundary). Emit nothing; the run itself is unaffected.
        if degraded {
            eprintln!(
                "lu-smt: --jit-trace-emit: session was degraded (a command was \
                 skipped natively); the clause-fold signature would under-represent \
                 the formula — nothing written",
            );
        } else if matches!(last, LastStatus::Unsat) && driver.nonnative_unsat_last {
            // #402 — the session's `unsat` came from a NON-native authority
            // (OxiZ delegation / CAS): the recorder captured no terminal
            // conflict, so the full event stream is consult-INERT (the
            // replay route derives its verdict from the events). Fall back
            // to the slim shape — signature digest + synthetic terminal —
            // which the consult's exact-match route certifies. Trust parity
            // with the live delegation (the Gap-A machinery already
            // synthesized the delegated-unsat cert this session).
            eprintln!(
                "lu-smt: --jit-trace-emit: the unsat was delegated (no native \
                 terminal conflict recorded); writing the slim exact-match \
                 shape instead of the inert event stream",
            );
            let trace = driver.solver.build_slim_jit_trace();
            if let Err(code) = emit_jit_trace_with(path, &trace) {
                return ExitCode::from(code);
            }
        } else {
            let trace = match driver.solver.take_jit_recording() {
                Some(tracer) => tracer
                    .finalize(adsmt_jit::GF2Snapshot::empty(), Vec::new())
                    .with_signature_digest(driver.solver.jit_trace_digest()),
                None => adsmt_jit::CdclTrace::new(adsmt_jit::GF2Snapshot::empty()),
            };
            if let Err(code) = emit_jit_trace_with(path, &trace) {
                return ExitCode::from(code);
            }
        }
    }
    if let Some(path) = cli.jit_trace_emit_slim.as_deref() {
        // §3.5.J slim-trace (verdict-only).  No recorder was installed,
        // so there's no event stream to drop — we synthesise the minimal
        // trace the consult's exact-match route reads (signature +
        // terminal `[Restart, Conflict@0]`).  Only meaningful on a clean
        // Unsat: that's the only verdict the consult certifies, and the
        // synthetic root conflict encodes exactly that.  A non-Unsat
        // session emits nothing (a slim trace of a Sat/Unknown verdict
        // would carry a contradiction marker the verdict didn't earn).
        // #402 — the Unsat may be a DELEGATED one (that has always been the
        // slim mode's remit: the verdict, not the native event stream), but
        // a DEGRADED session's under-representative signature must not be
        // recorded — see the twin gate on the full-emit path above.
        if degraded {
            eprintln!(
                "lu-smt: --jit-trace-emit-slim: session was degraded (a command \
                 was skipped natively); the clause-fold signature would \
                 under-represent the formula — nothing written",
            );
        } else if matches!(last, LastStatus::Unsat) {
            let trace = driver.solver.build_slim_jit_trace();
            if let Err(code) = emit_jit_trace_with(path, &trace) {
                return ExitCode::from(code);
            }
        } else {
            eprintln!(
                "lu-smt: --jit-trace-emit-slim: session verdict is `{}`, not \
                 `unsat`; nothing written (slim traces certify Unsat only)",
                last.label(),
            );
        }
    }
    ExitCode::from(last.exit_code())
}

/// §3.5.G — read a `.lutrace` v0 file and decode it via the
/// `adsmt-jit::cdcl_io` reader.  Errors map to lu-smt's
/// existing 12 (I/O) / 15 (corruption) exit-code shape.
fn load_jit_trace(path: &str) -> Result<adsmt_jit::CdclTrace, u8> {
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("lu-smt: cannot read --jit-trace-load {path}: {e}");
            return Err(12);
        }
    };
    adsmt_jit::read_trace(&bytes).map_err(|e| {
        eprintln!("lu-smt: --jit-trace-load {path} decode: {e}");
        15
    })
}

/// §3.5.G / verus-fork rc.18 retry (b') — write the supplied
/// `.lutrace` artefact at `path`.  Caller supplies the
/// finalised `CdclTrace`; for sessions that ran a recording
/// `(check-sat)` this is the populated tracer's
/// `finalize(...)` output, otherwise it's an empty trace.
fn emit_jit_trace_with(path: &str, trace: &adsmt_jit::CdclTrace) -> Result<(), u8> {
    let mut file = match std::fs::File::create(path) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("lu-smt: cannot create --jit-trace-emit {path}: {e}");
            return Err(12);
        }
    };
    if let Err(e) = adsmt_jit::write_trace(&mut file, trace) {
        eprintln!("lu-smt: --jit-trace-emit write failed: {e}");
        return Err(14);
    }
    Ok(())
}

/// Read the driver's assertion ledger + qid sidetable and emit a
/// `.luart` v0 artifact at `output`.  SHA-256 is the
/// `--aot-sha` override when supplied, otherwise the digest of the
/// concrete bytes lu-smt parsed (`input_source`).  In streaming
/// mode without a recorded source, lu-smt falls back to the empty
/// digest — callers that rely on the digest should supply it
/// explicitly via `--aot-sha`.
fn bake_to_path(
    driver: &Driver,
    cli: &Cli,
    output: &str,
    input_source: Option<&str>,
    // #69 — was a command skipped natively while the prelude was being read?
    degraded: bool,
) -> Result<(), u8> {
    use sha2::{Digest, Sha256};

    // #69 — REFUSE to bake a degraded session.
    //
    // A skipped command means the driver's `assertions` are a SUBSET of the
    // prelude the caller handed us, and the bank records no trace of that: the
    // header carries the SHA-256 of the FULL prelude text, so a later
    // `--aot-load` believes it restored the whole thing. That session is not
    // marked `degraded` either — the flag lives in the process that baked —
    // so its `(check-sat)` answers CONFIDENTLY over the smaller theory. Fewer
    // constraints admit more models, so the direction that breaks is `sat`,
    // and it breaks silently:
    //
    // ```text
    // prelude: (declare-fun f (Int) Int) (declare-const s String)
    //          (assert (and (= (f 0) 1) (= (str.len s) 3)))   ← skipped whole
    // query:   (assert (= (f 0) 2)) (check-sat)
    //   lu-smt --aot-load  →  sat        z3 on the concatenation  →  unsat
    // ```
    //
    // This is the same argument the two `--jit-trace-emit` gates below make,
    // for the same reason: an artefact recorded under an under-representative
    // view of the formula gets replayed against a formula it never earned. The
    // bake is a build step, so refusing is cheap and visible — and the real
    // verus prelude (1505 lines) bakes with no skips at all, so nothing that
    // works today starts failing.
    //
    // There is deliberately no override flag. An escape hatch here would be a
    // trust source no later step can re-check: the loaded session cannot tell
    // a complete bank from an incomplete one, which is precisely the defect.
    if degraded {
        eprintln!(
            "lu-smt: --aot-bake: a command was skipped natively, so the bank \
             would hold a SUBSET of the prelude while claiming the full \
             prelude's SHA-256 — a session loading it would answer `sat` over \
             the smaller theory. Nothing written; fix or remove the skipped \
             command (see the diagnostics above)."
        );
        return Err(11);
    }

    let sha: [u8; 32] = match &cli.aot_sha {
        Some(hex) => match decode_sha_hex(hex) {
            Some(bytes) => bytes,
            None => {
                eprintln!(
                    "lu-smt: --aot-sha must be 64 hex characters (SHA-256)",
                );
                return Err(13);
            }
        },
        None => {
            let mut hasher = Sha256::new();
            if let Some(src) = input_source {
                hasher.update(src.as_bytes());
            }
            hasher.finalize().into()
        }
    };
    let assertions: Vec<adsmt_aot::Assertion> = driver
        .assertions
        .iter()
        .zip(driver.assertion_qids.iter())
        .map(|(t, q)| adsmt_aot::Assertion {
            term: t.clone(),
            qid: q.clone(),
        })
        .collect();
    let mut file = match std::fs::File::create(output) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("lu-smt: cannot create {output}: {e}");
            return Err(12);
        }
    };
    let version = env!("CARGO_PKG_VERSION");

    // §1.1 / verus-fork rc.18 retry (a') — unified
    // PoolBuilder.  Pre-rc.19 the v0 sections (header + pool
    // + assertion list) flowed through `write_luart`'s
    // self-contained PoolBuilder while the v1 CDCL section
    // built its *own* PoolBuilder inside `build_cdcl_section`.
    // Whenever the CDCL section's Phase-2/3 walks discovered
    // a Term the assertion DAG didn't carry (Tseitin aux
    // atoms, post-flatten `Lit::atom`s, synthesised
    // `Term::var(key, Bool)` for residual `CdclState`
    // bookkeeping), it would intern that Term at an index
    // the v0 sections' pool never had — the loader saw a
    // `.luart-cdcl` v1.1 artefact whose CDCL section
    // referenced pool indices past the assertion-list pool
    // length.  Routing both halves through a single builder
    // makes the v0 pool the union of every atom the v1
    // section needs.
    let mut builder = adsmt_aot::PoolBuilder::new();
    let assertion_entries: Vec<adsmt_aot::AssertionEntry> = assertions
        .iter()
        .map(|a| builder.ingest(a))
        .collect();
    let mut atom_key_to_pool_idx: std::collections::HashMap<String, u32> =
        std::collections::HashMap::new();
    // Phase 1 — assertion sub-terms.
    for a in &assertions {
        collect_atom_mapping(&a.term, &mut builder, &mut atom_key_to_pool_idx);
    }
    // CDCL section preparation — must happen *before* the
    // builder is consumed by `into_entries`, because Phase
    // 2/3 may install new pool entries that the v0 sections
    // emit alongside the assertions.
    let cdcl_section = if cli.aot_include_cdcl {
        let binary_sha = match current_binary_sha256() {
            Ok(s) => s,
            Err(e) => {
                eprintln!("lu-smt: cannot SHA-256 current binary: {e}");
                return Err(12);
            }
        };
        Some(build_cdcl_section(
            driver,
            binary_sha,
            &mut builder,
            &mut atom_key_to_pool_idx,
        ))
    } else {
        None
    };
    // Drain the builder.  Every pool entry we'll emit lives
    // in `pool`, including the CDCL section's Phase-2/3
    // additions if `--aot-include-cdcl` ran.
    let pool = builder.into_entries();
    let header = adsmt_aot::LuartHeader::new(
        sha,
        version,
        pool.len() as u64,
        assertion_entries.len() as u64,
    );
    if let Err(e) = adsmt_aot::write_header(&mut file, &header) {
        eprintln!("lu-smt: bake header write failed: {e}");
        return Err(14);
    }
    for e in &pool {
        if let Err(err) = adsmt_aot::write_pool_entry(&mut file, e) {
            eprintln!("lu-smt: bake pool-entry write failed: {err}");
            return Err(14);
        }
    }
    for e in &assertion_entries {
        if let Err(err) = adsmt_aot::write_assertion(&mut file, e) {
            eprintln!("lu-smt: bake assertion write failed: {err}");
            return Err(14);
        }
    }
    if let Some(section) = cdcl_section {
        if let Err(e) = adsmt_aot::write_cdcl_section(&mut file, &section) {
            eprintln!("lu-smt: cdcl section write failed: {e}");
            return Err(14);
        }
    }
    Ok(())
}

/// §1.1 / §3.5.B real-bake glue: pull the post-BCP CDCL
/// snapshot out of the driver's solver and serialise it into a
/// `.luart-cdcl` v1 `CdclSection`.  The atom-key → pool-index
/// table is built by interning every `Term` mentioned in the
/// `assertions` argument (and recursively its sub-terms) into
/// a fresh `PoolBuilder`; the hash-cons cache guarantees that
/// the indices match the ones the v0 sections emitted, so
/// loaders can look up the v1 section's atom references
/// against the same pool.
fn build_cdcl_section(
    driver: &Driver,
    binary_sha: [u8; 32],
    builder: &mut adsmt_aot::PoolBuilder,
    atom_key_to_pool_idx: &mut std::collections::HashMap<String, u32>,
) -> adsmt_aot::CdclSection {
    let (clauses, state, had_opaque) = driver.solver.dump_cdcl_state();
    // Phase 2 — intern every CNF-flattened atom into the
    // *shared* PoolBuilder so the v0 pool sees the same
    // entries the v1 section's atom indices will reference.
    // The verus-fork rc.17 retry bake tripped a `u32::MAX`
    // sentinel here; the rc.18 retry tripped a topologically-
    // invalid pool index (entry 6542 pointing at 6550)
    // because a *separate* PoolBuilder was used for the v1
    // section.  Sharing the builder closes both failure
    // modes — any new entry Phase 2/3 installs lands in the
    // same pool the v0 sections will emit, so the v1
    // section's references always point into the same
    // address space.
    for c in &clauses {
        for l in c {
            collect_atom_mapping(&l.atom, builder, atom_key_to_pool_idx);
        }
    }
    // Phase 3 — register any residual atom-keys the engine's
    // CdclState surfaced from internal bookkeeping (e.g.
    // `activity` / `saved_phase` keys whose source `Lit::atom`
    // string round-trip differs from `Term::to_string()` for
    // hash-cons reasons).  We synthesise a `Term::var(name,
    // Bool)` for every still-unmapped key — the hash-cons
    // cache collapses it onto whichever canonical `Term`
    // already exists if the key shape matches.
    let leftover_keys: Vec<String> = state
        .trail
        .iter()
        .map(|e| e.atom.to_string())
        .chain(state.watch_entries().into_iter().map(|(k, _, _)| k.to_string()))
        .chain(state.activity.keys().map(|k| k.to_string()))
        .chain(state.saved_phase.keys().map(|k| k.to_string()))
        .filter(|k| !atom_key_to_pool_idx.contains_key(k))
        .collect();
    for k in &leftover_keys {
        let synth = adsmt_core::Term::var(k, adsmt_core::Type::bool_());
        let idx = builder.intern(&synth);
        atom_key_to_pool_idx.insert(k.clone(), idx);
        atom_key_to_pool_idx.entry(synth.to_string()).or_insert(idx);
    }
    // After Phase 1+2+3, every CdclState atom-key reachable
    // by the writer should be mapped.  Defence-in-depth:
    // anything that *still* doesn't resolve we drop from the
    // emitted entry rather than ship a `u32::MAX` sentinel
    // through to the reader.
    let lookup = |k: &str| -> Option<u32> {
        atom_key_to_pool_idx.get(k).copied()
    };

    let cdcl_clauses: Vec<adsmt_aot::CdclClause> = clauses
        .iter()
        .map(|c| adsmt_aot::CdclClause {
            lits: c
                .iter()
                .filter_map(|l| {
                    lookup(&l.atom.to_string()).map(|i| (i, l.polarity))
                })
                .collect(),
        })
        .collect();
    let trail: Vec<adsmt_aot::TrailEntry> = state
        .trail
        .iter()
        .filter_map(|e| {
            let idx = lookup(&e.atom.to_string())?;
            Some(adsmt_aot::TrailEntry {
                atom_pool_idx: idx,
                polarity: e.polarity,
                // v0.x: every trail entry the bake side
                // captures is at scope 0 (BCP fixpoint
                // without decisions), so it has no
                // per-query antecedent — `-1` sentinel per
                // the §3.5.A counter-ack §(c) ack.
                reason_clause_idx: -1,
            })
        })
        .collect();
    let watches: Vec<adsmt_aot::WatchEntry> = state
        .watch_entries()
        .into_iter()
        .filter_map(|(atom_key, polarity, clauses)| {
            let idx = lookup(&atom_key.to_string())?;
            Some(adsmt_aot::WatchEntry {
                atom_pool_idx: idx,
                polarity,
                watching_clauses: clauses.iter().map(|&i| i as u32).collect(),
            })
        })
        .collect();
    let vsids: Vec<adsmt_aot::VsidsEntry> = state
        .activity
        .iter()
        .filter_map(|(atom_key, activity)| {
            let idx = lookup(&atom_key.to_string())?;
            Some(adsmt_aot::VsidsEntry {
                atom_pool_idx: idx,
                activity: *activity,
            })
        })
        .collect();
    let saved_phase: Vec<adsmt_aot::SavedPhaseEntry> = state
        .saved_phase
        .iter()
        .filter_map(|(atom_key, polarity)| {
            let idx = lookup(&atom_key.to_string())?;
            Some(adsmt_aot::SavedPhaseEntry {
                atom_pool_idx: idx,
                polarity: *polarity,
            })
        })
        .collect();
    // §3.3 / §3.5.A v1.1 — Stålmarck-saturated implication
    // graph baked alongside the CDCL state.  Build the
    // binary-clause subset of the prelude, run simple-rule
    // saturation + one round of dilemma-rule saturation, then
    // project the resulting edges into the v1.1 wire shape.
    let stalmarck_edges = stalmarck_edges_for(&clauses, &lookup);
    // rc.34.4 — precompute the prelude's order-independent clause-fold
    // once, here at bake, so the §3.5.J `--jit-trace-load` consult can
    // `combine` it with only the per-query delta each `(check-sat)`
    // (`O(query)`) instead of re-canonicalising the whole prelude every
    // query.  Folded from the engine's full flattened `clauses` via the
    // exact same `clause_set_fold` the load side uses, so the stored
    // value is byte-identical to a load-time recompute over the
    // reconstructed prelude (the load side recomputes it for banks that
    // predate this field).
    let prelude_clause_fold = Some(adsmt_engine::solver::clause_set_fold(clauses.iter()));
    adsmt_aot::CdclSection {
        binary_sha256: binary_sha,
        flatten_version: FLATTEN_VERSION,
        clauses: cdcl_clauses,
        trail,
        watches,
        vsids,
        saved_phase,
        stalmarck_edges,
        // rc.28 (S.1-AOT) — propagate the bake-time opaque flag so
        // the load-side `restore_cdcl_state_into` re-arms the
        // `Sat`→`Unknown` downgrade.  Without this, a baked OR-of-AND
        // alongside a flattenable `(assert false)` would return `sat`
        // under `--aot-load` (the soundness gap verus-fork reported).
        had_opaque,
        prelude_clause_fold,
    }
}

/// §3.3 / §3.5.A v1.1 glue: lift every binary clause out of
/// the engine's CNF, build an [`adsmt_stalmarck::ImplicationGraph`]
/// from the resulting two-literal subset, run simple-rule
/// saturation + one dilemma-rule round, then translate the
/// final edge set into `.luart-cdcl` `StalmarckEdge` records.
/// Atom-key → pool-index translation reuses the `lookup`
/// closure the caller threads through (any edge whose endpoint
/// cannot be resolved is dropped silently — the v1 reader
/// rejects out-of-range indices on its own).
fn stalmarck_edges_for(
    clauses: &[adsmt_engine::cnf::Clause],
    lookup: &dyn Fn(&str) -> Option<u32>,
) -> Vec<adsmt_aot::StalmarckEdge> {
    let mut binary: Vec<Vec<adsmt_stalmarck::Lit>> = Vec::new();
    for c in clauses {
        if c.len() != 2 {
            continue;
        }
        binary.push(
            c.iter()
                .map(|l| adsmt_stalmarck::Lit {
                    atom: l.atom.to_string(),
                    polarity: l.polarity,
                })
                .collect(),
        );
    }
    if binary.is_empty() {
        return Vec::new();
    }
    let mut graph = adsmt_stalmarck::from_binary_clauses(&binary);
    let saturator = adsmt_stalmarck::Saturator::new();
    saturator.saturate_simple(&mut graph);
    let _ = saturator.n_saturate(&mut graph, 1);
    let mut out = Vec::new();
    for from in graph.keys_iter().cloned().collect::<Vec<_>>() {
        let Some(from_idx) = lookup(&from.atom) else {
            continue;
        };
        for to in graph.successors(&from).cloned().collect::<Vec<_>>() {
            let Some(to_idx) = lookup(&to.atom) else {
                continue;
            };
            out.push(adsmt_aot::StalmarckEdge {
                from_atom_pool_idx: from_idx,
                from_polarity: from.polarity,
                to_atom_pool_idx: to_idx,
                to_polarity: to.polarity,
            });
        }
    }
    out
}

/// Walk `t` post-order and intern every sub-term into
/// `builder`, recording each term's `to_string()` rendering →
/// pool-index mapping in `map`.  Used by the bake-side glue
/// to make `Lit::atom: Term` references findable by the
/// `atom_key: String` keys the engine's CDCL state machine
/// holds.
fn collect_atom_mapping(
    t: &adsmt_core::Term,
    builder: &mut adsmt_aot::PoolBuilder,
    map: &mut std::collections::HashMap<String, u32>,
) {
    use adsmt_core::TermInner;
    let idx = builder.intern(t);
    map.insert(t.to_string(), idx);
    match t.kind() {
        TermInner::Var(_) | TermInner::Const(_) => {}
        TermInner::App(f, x) => {
            collect_atom_mapping(f, builder, map);
            collect_atom_mapping(x, builder, map);
        }
        TermInner::Lam(_, body) => {
            collect_atom_mapping(body, builder, map);
        }
    }
}

/// `flatten_to_clauses` semantic version recorded in the
/// `.luart-cdcl` v1 header.  Bumped on any breaking change to
/// the flattener's clause-level output; the loader rejects a
/// stale artefact with a typed error so vargo's cache-key logic
/// can re-bake.  Starts at 0 — bump on the next breaking change
/// in `adsmt-engine::cnf::flatten_to_clauses`.
const FLATTEN_VERSION: u32 = 0;

/// SHA-256 of the `lu-smt` binary currently executing.
/// `current_exe()` resolves the on-disk path (`/proc/self/exe`
/// on Linux); reading and hashing it once at bake time pays
/// ~2 ms which §3.5's `~5.3 s` → `~50 ms` win dwarfs by four
/// orders of magnitude.  Future versions may cache through a
/// `OnceCell` if the bake path runs more than once per process.
fn current_binary_sha256() -> std::io::Result<[u8; 32]> {
    use sha2::{Digest, Sha256};
    let path = std::env::current_exe()?;
    let bytes = std::fs::read(path)?;
    let mut hasher = Sha256::new();
    hasher.update(&bytes);
    Ok(hasher.finalize().into())
}

/// Read a `.luart` v0-or-v1 artefact off disk + reconstruct its
/// prelude DAG, pairing it with the optional v1 CDCL section
/// when present.  v0 uses the simple `fs::read` path; mmap is
/// a v1 optimisation (the bake-side cost is what currently
/// dominates).  Returns the exit code shape lu-smt uses
/// elsewhere — 12 for I/O failures, 15 for `.luart` corruption.
fn load_aot_prelude(
    path: &str,
) -> Result<adsmt_aot::ReconstructedCdclPrelude, u8> {
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("lu-smt: cannot read --aot-load {path}: {e}");
            return Err(12);
        }
    };
    adsmt_aot::reconstruct_with_cdcl(&bytes).map_err(|e| {
        eprintln!("lu-smt: --aot-load {path} decode/reconstruct: {e}");
        15
    })
}

fn decode_sha_hex(hex: &str) -> Option<[u8; 32]> {
    if hex.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, byte) in out.iter_mut().enumerate() {
        let hi = u8::from_str_radix(&hex[2 * i..2 * i + 1], 16).ok()?;
        let lo = u8::from_str_radix(&hex[2 * i + 1..2 * i + 2], 16).ok()?;
        *byte = (hi << 4) | lo;
    }
    Some(out)
}

/// Dispatch one already-parsed command and surface verdict output.
/// Returns `Some(code)` only when the dispatcher signals the program
/// should terminate (an `Exit` command or an error mapped to a
/// non-zero exit code); otherwise `None` to let the caller keep
/// going.  The function also takes care of flushing `stdout` so
/// streaming consumers don't get stuck behind a write buffer.
/// rc.30 (Y4) — OxiZ delegation backend.  adsmt's native engine
/// (Path A+B) is the abductive + ITP layer; the heavy SAT / theory /
/// quantifier solving is OxiZ's job.  When the native `(check-sat)`
/// can't decide an obligation (`Unknown` — e.g. a vstd-scale query
/// with the full Poly/fuel quantifier encoding), we replay the
/// accumulated SMT-LIB `history` through the vendored OxiZ solver and
/// take its verdict.  Opt-in + path-explicit via `ADSMT_OXIZ_PATH`
/// (unset → unchanged native behaviour).  OxiZ is a 100%-Z3-parity
/// reimplementation, so trusting its `sat`/`unsat` is sound.
fn oxiz_fallback(history: &str) -> Option<LastStatus> {
    // Prefer the in-process OxiZ engine (no subprocess) when the
    // `oxiz` feature is compiled in; otherwise use the
    // `ADSMT_OXIZ_PATH` subprocess oracle.
    #[cfg(feature = "oxiz")]
    if let Some(v) = oxiz_inproc(history) {
        return Some(v);
    }
    oxiz_subprocess(history)
}

/// rc.30 — pick the last `sat`/`unsat`/`unknown` from OxiZ's output
/// (it echoes one verdict per `(check-sat)` in the replayed prefix;
/// the last is this query's).
fn oxiz_pick_last<'a, I: Iterator<Item = &'a str>>(lines: I) -> Option<LastStatus> {
    let mut found = None;
    let mut full_tok = None;
    for l in lines {
        let t = l.trim();
        // The collapsed tokens AND the `--output-mode full` 5-level tokens both
        // map to the tri-state `LastStatus` (the exit-code ABI). The raw token is
        // stashed for the Full-mode print site.
        let status = match t {
            "unsat" | "definite-unsat" => LastStatus::Unsat,
            "sat" | "definite-sat" => LastStatus::Sat,
            "unknown" | "possibly-sat" | "possibly-unsat" => LastStatus::Unknown,
            _ => continue,
        };
        found = Some(status);
        full_tok = Some(t.to_string());
    }
    LAST_FULL_TOKEN.with(|c| *c.borrow_mut() = full_tok);
    found
}

/// rc.30 — in-process OxiZ delegation via `Context::execute_script`
/// (parse + run the buffered SMT-LIB on a fresh OxiZ context,
/// returning the per-`check-sat` verdicts).  No subprocess.
#[cfg(feature = "oxiz")]
fn oxiz_inproc(history: &str) -> Option<LastStatus> {
    let debug = std::env::var_os("ADSMT_OXIZ_DEBUG").is_some();
    // Feed the WHOLE buffer as ONE `execute_script` (batch) FIRST — this is the
    // exact call the z3-parity corpus harness and the OxiZ file CLI make, so it
    // is the verdict-validated path. It is also faster than the per-command feed
    // (the theory-aware abduce delegates the ~44 KB prelude once per subset;
    // batch ≈0.7 s/subset vs the per-command ≈0.95 s, since the one-at-a-time
    // feed pays a fresh parser setup per command). OxiZ's batch parse mis-handles
    // SOME large multi-command inputs ("expected ')', found LParen"), so on a
    // parse error fall back to the robust one-command-at-a-time feed (fresh
    // Context, no partial state). verus-fork 2026-06-21 eqvars.
    {
        let mut ctx = oxiz_ctx();
        if let Ok(out) = ctx.execute_script(history) {
            let last = oxiz_pick_last(out.iter().map(String::as_str));
            if debug {
                eprintln!("[oxiz_inproc] BATCH ok {}B last={last:?}", history.len());
            }
            return last;
        } else if debug {
            eprintln!("[oxiz_inproc] batch parse failed, per-command fallback");
        }
    }
    let mut ctx = oxiz_ctx();
    let mut last = None;
    for cmd in split_top_level_sexprs(history) {
        match ctx.execute_script(cmd) {
            Ok(out) => {
                if let Some(v) = oxiz_pick_last(out.iter().map(String::as_str)) {
                    last = Some(v);
                }
            }
            Err(e) => {
                if debug {
                    eprintln!("[oxiz_inproc] ERR on cmd ({}B): {e:?}", cmd.len());
                }
                return None;
            }
        }
    }
    if debug {
        eprintln!("[oxiz_inproc] per-command OK history={}B last={last:?}", history.len());
    }
    last
}

/// completeness-check (A) — the persistent in-process delegation context.
/// `oxiz_inproc` recreates a fresh `Context` and re-feeds the WHOLE history
/// on every delegation, so for a streaming session that shares one big
/// prelude across many obligations the per-`(check-sat)` cost is O(prelude).
/// This keeps ONE context alive and feeds only the un-fed suffix of the
/// growing `history`, so the prelude is asserted ONCE and per-obligation
/// delegation is O(query delta). `(reset)`/`(push)`/`(pop)` in the suffix
/// keep the context in lock-step (OxiZ applies them), so the incremental
/// state is identical to a fresh full re-feed. Soundness-neutral — only the
/// wall changes, never the verdict.
#[cfg(feature = "oxiz")]
struct OxizPersist {
    ctx: oxiz_solver::Context,
    fed_len: usize,
}

#[cfg(feature = "oxiz")]
thread_local! {
    static OXIZ_PERSIST: std::cell::RefCell<Option<OxizPersist>> =
        const { std::cell::RefCell::new(None) };
}

/// completeness-check (A) — feed only `history[fed_len..]` to the persistent
/// context. Falls back to a fresh full re-feed (`oxiz_inproc`) if the context
/// is absent, the history shrank/diverged from the fed prefix, or a command
/// errors mid-feed (so correctness is never worse than the stateless path).
#[cfg(feature = "oxiz")]
fn oxiz_inproc_persistent(history: &str) -> Option<LastStatus> {
    let debug = std::env::var_os("ADSMT_OXIZ_DEBUG").is_some();
    OXIZ_PERSIST.with(|cell| {
        let mut slot = cell.borrow_mut();
        let reuse = matches!(slot.as_ref(), Some(p)
            if history.len() >= p.fed_len && history.is_char_boundary(p.fed_len));
        if !reuse {
            *slot = Some(OxizPersist { ctx: oxiz_ctx(), fed_len: 0 });
        }
        let p = slot.as_mut().expect("just set");
        let delta = &history[p.fed_len..];
        let mut last = None;
        for cmd in split_top_level_sexprs(delta) {
            match p.ctx.execute_script(cmd) {
                Ok(out) => {
                    if let Some(v) = oxiz_pick_last(out.iter().map(String::as_str)) {
                        last = Some(v);
                    }
                }
                Err(e) => {
                    // The persistent context is now in an unknown partial
                    // state — drop it and fall back to a fresh full re-feed.
                    if debug {
                        eprintln!("[oxiz_persist] ERR mid-feed, fresh re-feed: {e:?}");
                    }
                    *slot = None;
                    drop(slot);
                    return oxiz_inproc(history);
                }
            }
        }
        p.fed_len = history.len();
        if debug {
            eprintln!(
                "[oxiz_persist] delta={}B total={}B last={last:?}",
                delta.len(),
                history.len()
            );
        }
        last
    })
}

/// completeness-check (A) — the streaming-path delegation entry: persistent
/// in-process context first, then the subprocess oracle. Distinct from
/// [`oxiz_fallback`] (the stateless full-refeed) used by the file path and the
/// independent-query abductive path.
fn oxiz_fallback_streaming(history: &str) -> Option<LastStatus> {
    #[cfg(feature = "oxiz")]
    if let Some(v) = oxiz_inproc_persistent(history) {
        return Some(v);
    }
    oxiz_subprocess(history)
}

/// rc.30 — split an SMT-LIB transcript into its top-level
/// S-expressions (balanced parens, respecting `"…"` strings and
/// `;…` line comments).  Used to feed the OxiZ delegation one
/// command at a time, and (rc.36) to filter the abductive commands
/// out of the buffer before delegating an abduce check-sat.
fn split_top_level_sexprs(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let (mut depth, mut start) = (0i32, 0usize);
    let (mut in_str, mut esc, mut in_comment) = (false, false, false);
    let mut started = false;
    for (i, &b) in bytes.iter().enumerate() {
        let ch = b as char;
        if in_comment {
            if ch == '\n' {
                in_comment = false;
            }
            continue;
        }
        if in_str {
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            ';' => in_comment = true,
            '"' => in_str = true,
            '(' => {
                if depth == 0 {
                    start = i;
                    started = true;
                }
                depth += 1;
            }
            ')' => {
                depth -= 1;
                if depth == 0 && started {
                    out.push(&s[start..=i]);
                    started = false;
                }
            }
            _ => {}
        }
    }
    out
}

/// rc.30 — subprocess OxiZ oracle (`ADSMT_OXIZ_PATH`), used when the
/// in-process `oxiz` feature is not compiled in.
fn oxiz_subprocess(history: &str) -> Option<LastStatus> {
    use std::io::Write;
    use std::process::{Command as PCommand, Stdio};
    let path = std::env::var("ADSMT_OXIZ_PATH").ok()?;
    let mut child = PCommand::new(&path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    {
        let mut stdin = child.stdin.take()?;
        stdin.write_all(history.as_bytes()).ok()?;
    } // drop → EOF
    let out = child.wait_with_output().ok()?;
    let text = String::from_utf8_lossy(&out.stdout);
    oxiz_pick_last(text.lines())
}

/// rc.30 — is the OxiZ delegation backend configured?  True when the
/// in-process `oxiz` feature is compiled in, or the `ADSMT_OXIZ_PATH`
/// subprocess oracle is set.
fn oxiz_available() -> bool {
    cfg!(feature = "oxiz") || std::env::var_os("ADSMT_OXIZ_PATH").is_some()
}

/// `ADSMT_NO_DELEGATION=1` — decide with the NATIVE engine only.
///
/// Added so a downstream can measure what adsmt proves on its own, without a
/// rebuild. The build-time `--features oxiz` switch cannot answer that question
/// for someone consuming a shipped binary, and the answer matters: a sweep of
/// the 209-row lu-kb corpus with delegation removed found that 90 of the 171
/// delegation-verified rows already close natively
/// (`adsmt-delegate/corpus-triage/2026-08-30-native-only-lukb-verdicts.tsv`),
/// so "how much of the ledger rests on trusting the delegate" was being
/// overstated by a factor of nearly two.
///
/// This suppresses the delegation CALL. It does not weaken any verdict: a
/// session that needed the delegate to be sound (`degraded`) reports `Unknown`
/// rather than the native answer — see the guard at the delegation site. So the
/// switch can only move verdicts toward `unknown`, never toward a wrong one.
///
/// Read per call rather than cached: this is consulted once per `(check-sat)`,
/// not in any hot path.
fn no_delegation() -> bool {
    std::env::var_os("ADSMT_NO_DELEGATION").is_some_and(|v| v == "1" || v == "true")
}

fn dispatch_one(
    driver: &mut Driver,
    last: &mut LastStatus,
    cli: &Cli,
    cmd: Command,
    pos: Position,
    history: &str,
    degraded: &mut bool,
    // completeness-check (A): the streaming path passes a GROWING history, so
    // its delegation reuses a persistent OxiZ context (prelude asserted once).
    // The file path passes a per-command PREFIX of the source (#397 — both
    // paths agree that `history` ends at the CURRENT command, so the replay's
    // last verdict is this query's), but keeps the stateless full-refeed.
    streaming: bool,
) -> Option<ExitCode> {
    use std::io::Write;
    let result = driver.dispatch(cmd, pos, history);
    let outcome = match result {
        DispatchResult::Continue => None,
        DispatchResult::CheckSat(status) => {
            // #402 — reset the non-native-authority marker for THIS check;
            // the `record_delegated_unsat` / `record_cas_unsat` overrides
            // below re-arm it when the verdict comes from OxiZ / CAS.
            driver.nonnative_unsat_last = false;
            // P1: did OxiZ delegation run this check? Only then is the thread-local
            // 5-level token valid for the Full-mode print (a native-only verdict
            // must not reuse a stale token from a previous delegation).
            let delegated_ran = *degraded || matches!(status, LastStatus::Unknown);
            // rc.30 — OxiZ delegation.  Delegate when the native
            // engine couldn't decide (`Unknown`) OR the session is
            // `degraded` (a constraint was skipped natively because
            // it used an unsupported construct — trusting the native
            // verdict would then be UNSOUND, since OxiZ replays the
            // full, correct buffer).
            let status = if delegated_ran {
                // #401 — delegate the FOLDED view (AOT prelude + session text)
                // so OxiZ sees the constraints the native engine restored.
                let hist = driver.delegation_history(history);
                let delegated = if no_delegation() {
                    // Delegation-free measurement path. Skipping the call is
                    // NOT the same as the call failing to reach a verdict —
                    // both land on `None` here, and the guard below is what
                    // makes either one sound on a degraded session.
                    None
                } else if streaming {
                    oxiz_fallback_streaming(&hist)
                } else {
                    oxiz_fallback(&hist)
                };
                // #401 — an UNFOLDABLE prelude leaves the delegation deciding a
                // strict SUBSET of the constraints: `Unsat` transfers (more
                // constraints only shrink the model set), `Sat` does NOT —
                // downgrade it to the sound `Unknown` (and re-aim the 5-level
                // token so `--output-mode full` prints the honest level).
                let delegated = match delegated {
                    Some(LastStatus::Sat) if driver.aot_delegation_blind => {
                        LAST_FULL_TOKEN
                            .with(|c| *c.borrow_mut() = Some("possibly-sat".to_string()));
                        Some(LastStatus::Unknown)
                    }
                    d => d,
                };
                // A DEGRADED session whose delegation produced no verdict must
                // NOT fall through to the native one.
                //
                // This was an OPEN HOLE, not a hypothetical: `oxiz_fallback`
                // answers `None` whenever the in-process parse/exec fails AND
                // no `ADSMT_OXIZ_PATH` subprocess is configured, and the old
                // `delegated.unwrap_or(status)` then printed the native verdict
                // on exactly the sessions whose native verdict the comment above
                // calls UNSOUND. The delegation was carrying the soundness
                // argument, so any path where it does not run needs the argument
                // made explicitly.
                //
                // `Unknown` rather than the native answer, because `degraded` is
                // a far blunter flag than "one conjunct was dropped": of its
                // reachable producers only `Command::Assert` (main.rs, the
                // `assert_expr` error arm) drops a conjunct. The others skip a
                // DECLARATION, skip a macro DEFINITION — which changes how later
                // terms are interpreted rather than removing a constraint — or,
                // in `register_datatypes`, leave a datatype HALF-APPLIED with
                // its sort registered and its laws missing. "Dropping a conjunct
                // only weakens the conjunction, so `unsat` transfers" is a sound
                // argument for one of those and not for the rest, and the flag
                // cannot tell them apart.
                let v = match delegated {
                    Some(d) => d,
                    None if *degraded => {
                        LAST_FULL_TOKEN.with(|c| {
                            *c.borrow_mut() = Some(
                                match status {
                                    LastStatus::Unsat => "possibly-unsat",
                                    _ => "possibly-sat",
                                }
                                .to_string(),
                            );
                        });
                        LastStatus::Unknown
                    }
                    None => status,
                };
                // Keep the driver's `last_result` consistent with the delegated
                // verdict, so an interleaved `(get-model)` / `(get-info
                // :reason-unknown)` doesn't contradict the printed line (else Verus's
                // error-discovery reads a stale `(incomplete …)` after `unsat` and
                // panics). rc.33 (Gap A): synthesise a cert for the delegated `unsat`
                // (the native check produced none).
                if matches!(v, LastStatus::Unsat) {
                    driver.record_delegated_unsat("oxiz");
                }
                // CAS delegation on a residual `Unknown` (OxiZ also couldn't decide):
                // classify the typed goal/hyps into an algebraic obligation, route it
                // to the manifest-enabled CAS backends, and (on a re-checked verdict)
                // discharge to `unsat`. `cas_delegate` returns a verdict only when a
                // witness re-checked (else `None`), so a CAS bug/mis-config leaves the
                // `Unknown` intact.
                #[cfg(feature = "cas")]
                let v = if matches!(v, LastStatus::Unknown) {
                    match driver.cas_delegate() {
                        Some(proof) => {
                            driver.record_cas_unsat(&proof);
                            LastStatus::Unsat
                        }
                        None => v,
                    }
                } else {
                    v
                };
                v
            } else {
                status
            };
            // F2 — CAS refutation of a (possibly-false) `sat`. A re-checked CAS verdict
            // proves the goal `G` VALID (the cofactor identity IS a validity proof), so
            // the query `H ∧ ¬G` is UNSAT — refuting a native/OxiZ confident `sat`,
            // which for a nonlinear obligation can be a FALSE-sat that bypasses the
            // `Unknown`-triggered delegation above (#347/#348 defeat OxiZ the same way).
            // Sound: faithful all-or-nothing extraction + exact `admit` re-check, so a
            // wrong/absent witness leaves the `sat` intact; runs only under
            // `cas_delegate`'s gates (manifest present, ledger in sync, one goal).
            #[cfg(feature = "cas")]
            let status = if matches!(status, LastStatus::Sat) {
                match driver.cas_delegate() {
                    Some(proof) => {
                        driver.record_cas_unsat(&proof);
                        LastStatus::Unsat
                    }
                    None => status,
                }
            } else {
                status
            };
            *last = status.clone();
            // P1: in `--output-mode full`, print the OxiZ delegation's un-collapsed
            // 5-level token when this check was delegated; otherwise (z3-compat, or
            // a native-only verdict) the collapsed label. The exit code (`last`)
            // stays the collapsed value — the frozen ABI is unchanged.
            let full_token =
                if delegated_ran { LAST_FULL_TOKEN.with(|c| c.borrow_mut().take()) } else { None };
            match full_token {
                Some(tok) if oxiz_output_full() => println!("{tok}"),
                _ => println!("{}", status.label()),
            }
            // Abductive verdicts always emit a single-line JSON
            // description of the ranked candidates on the line
            // immediately after the `abductive` label.  Front-ends
            // (Verus jsonl reporter, Lean4 `smt_abduce`) parse it
            // straight off stdout — no flag gating, since the
            // verdict itself is non-standard and the caller has
            // already opted into adsmt's abductive surface.
            if matches!(status, LastStatus::Abductive) {
                if let Some(SatResult::Abductive { candidates }) =
                    driver.last_result.as_ref()
                {
                    // Spontaneous T4 escalation — no consistency pass here
                    // (no assertion-stack context threaded through the
                    // verdict), so the `consistent` field is omitted.
                    println!("{}", abductive_candidates_json(candidates, None));
                }
            }
            if cli.audit_json {
                if let Some(cert) = driver.last_cert.as_ref() {
                    match adsmt_lints::audit_to_json(cert) {
                        Ok(json) => eprintln!("{json}"),
                        Err(e) => eprintln!(
                            "lu-smt: dead-pattern audit serialisation error: {e}"
                        ),
                    }
                } else {
                    eprintln!(
                        "lu-smt: --audit-json requested but the last verdict produced no cert"
                    );
                }
            }
            None
        }
        DispatchResult::Exit => Some(ExitCode::from(last.exit_code())),
        DispatchResult::Error(code, msg) => {
            // rc.30 — when OxiZ delegation is configured, a semantic /
            // convert error (codes 11 / 13 — an unsupported construct,
            // e.g. `ite`) is NON-fatal: skip the command natively,
            // mark the session `degraded` so the next `(check-sat)`
            // delegates to OxiZ (which replays the full buffer
            // including the skipped command), and keep the stream
            // alive.  IO / fatal errors still abort.
            //
            // rc.36 — but `--strict-commands` (batch validation) opts OUT
            // of this leniency: it must fail the run on a malformed command
            // regardless of OxiZ availability.  Otherwise a strict-mode
            // error that `recoverable_command_error` deliberately escalated
            // to `Error(13)` (e.g. a bad `(abduce …)` term — which OxiZ
            // can't rescue anyway: it has no `(abduce)`) would be silently
            // deferred and the run would exit 0.
            // `code == 13` used to be part of this guard and was DEAD: both of
            // its producers (`Command::Raw`'s unknown-command arm and
            // `recoverable_command_error`) emit 13 only when
            // `self.cfg.strict_commands` is set, which is wired 1:1 from
            // `cli.strict_commands` — the very flag this guard requires to be
            // OFF. Dropping it changes no behaviour and stops the comment above
            // from describing a path that cannot be taken.
            //
            // #68 — the recovery does NOT depend on a delegate being
            // configured. It used to: `oxiz_available()` gated the whole arm,
            // so a build without the `oxiz` feature and without
            // `ADSMT_OXIZ_PATH` exited on the spot and printed NO verdict line
            // at all. That is the worst of the three outcomes. A row that
            // produces no line is indistinguishable, to any ledger or
            // front-end that scrapes stdout, from a row that was never run —
            // and the session had already answered every earlier
            // `(check-sat)`, so the consumer sees a truncated transcript
            // rather than a failure. Skipping the command and marking the
            // session `degraded` is sound WITHOUT a delegate too, because the
            // `degraded` guard at the delegation site turns a missing
            // delegation into `Unknown` rather than into the native verdict
            // over the surviving subset. So the honest line gets printed and
            // the stream stays alive; only `--strict-commands` still aborts.
            if code == 11 && !cli.strict_commands {
                if oxiz_available() {
                    eprintln!("lu-smt: (native-skip, deferred to OxiZ) {msg}");
                } else {
                    eprintln!(
                        "lu-smt: (native-skip, no delegate configured — this \
                         session's verdicts degrade to `unknown`) {msg}"
                    );
                }
                *degraded = true;
                None
            } else {
                eprintln!("lu-smt: {msg}");
                Some(ExitCode::from(code))
            }
        }
    };
    // Flush after every dispatch so any `(echo)` / verdict output
    // reaches the parent process before the next command arrives —
    // critical for the streaming subprocess consumers documented
    // above.
    let _ = std::io::stdout().flush();
    outcome
}

/// Read `stdin` line by line and dispatch each top-level
/// S-expression as soon as its parens balance.  Tracks string
/// literals (`"…"`) and line comments (`;…\n`) so paren counts
/// inside them don't shift the depth.  Returns `Some(code)` if a
/// dispatcher result terminates the session early; otherwise `None`
/// (i.e. EOF reached cleanly).
fn run_stdin_streaming(
    driver: &mut Driver,
    last: &mut LastStatus,
    cli: &Cli,
    // #402 — the session-`degraded` flag is CALLER-owned now: the
    // `--jit-trace-emit[-slim]` sites in `main` must know whether any
    // command was skipped natively (a degraded session's clause-fold
    // signature under-represents the formula, so recording a verdict
    // under it could replay onto a DIFFERENT formula → false unsat).
    degraded: &mut bool,
) -> Result<Option<String>, ExitCode> {
    use std::io::BufRead;
    let stdin = std::io::stdin();
    let mut reader = stdin.lock();
    let mut accumulator = String::new();
    // rc.30 — full SMT-LIB transcript so far, for the OxiZ fallback.
    // (The `degraded` flag — set when a command was skipped natively →
    // check-sat must delegate to OxiZ for soundness — is the parameter.)
    let mut history = String::new();
    let mut line = String::new();
    let mut depth: i32 = 0;
    let mut in_string = false;
    let mut escape_next = false;
    let mut in_comment = false;
    // When bake mode is on, retain the full stdin transcript so the
    // bake-side SHA-256 over the prelude text can be computed
    // post-EOF (matching the `--aot-sha` semantics the file-input
    // path uses).
    let mut bake_source: Option<String> =
        if cli.aot_bake { Some(String::new()) } else { None };
    loop {
        line.clear();
        match reader.read_line(&mut line) {
            Ok(0) => break, // EOF
            Ok(_) => {
                for ch in line.chars() {
                    if in_comment {
                        if ch == '\n' {
                            in_comment = false;
                        }
                        continue;
                    }
                    if in_string {
                        if escape_next {
                            escape_next = false;
                        } else if ch == '\\' {
                            escape_next = true;
                        } else if ch == '"' {
                            in_string = false;
                        }
                        continue;
                    }
                    match ch {
                        ';' => in_comment = true,
                        '"' => in_string = true,
                        '(' => depth += 1,
                        ')' => {
                            depth -= 1;
                            if depth < 0 {
                                eprintln!("lu-smt: parse error: unbalanced ')'");
                                return Err(ExitCode::from(10));
                            }
                        }
                        _ => {}
                    }
                }
                if let Some(buf) = bake_source.as_mut() {
                    buf.push_str(&line);
                }
                accumulator.push_str(&line);
                if depth == 0 && !accumulator.trim().is_empty() {
                    let chunk = std::mem::take(&mut accumulator);
                    // rc.30 — grow the full SMT-LIB history so the
                    // OxiZ fallback can replay the prefix up to each
                    // `(check-sat)`.
                    history.push_str(&chunk);
                    let commands = match parse_smtlib_positioned(&chunk) {
                        Ok(c) => c,
                        Err(e) => {
                            eprintln!("lu-smt: parse error: {e}");
                            return Err(ExitCode::from(10));
                        }
                    };
                    for (cmd, pos) in commands {
                        if let Some(code) = dispatch_one(
                            driver, last, cli, cmd, pos, &history, degraded,
                            true, // streaming: growing history → persistent delegation
                        ) {
                            return Err(code);
                        }
                    }
                }
            }
            Err(e) => {
                eprintln!("lu-smt: stdin read error: {e}");
                return Err(ExitCode::from(12));
            }
        }
    }
    Ok(bake_source)
}

/// Render the engine's ranked abductive candidates as a single-line
/// JSON object. Field shape matches Y4's
/// `smt-cross-validation-tracker.md` §9 normative schema:
///
/// ```text
/// {"abductive_candidates":[
///   {"rank":1,"score":1.025,
///    "term":"(> x 0)",
///    "hypotheses":["(> x 0)"],"explanations":[null],"sources":["…"]},
///   …
/// ]}
/// ```
///
/// `rank` is the 1-based position in the input vector (the caller
/// already returns candidates sorted ascending by score — the SLD path
/// via `adsmt_abduce::rank::{rank_candidates, rank_candidates_weighted}`,
/// the theory-search path via `abduce_theory`'s own explicit sort using
/// the SAME `adsmt_abduce::rank::candidate_cost`, see P3). `score` is the
/// raw adsmt-abduce weighted-MPE cost (smaller = cheaper = stronger);
/// with no declared `:weight` this is exactly the pre-P3
/// cardinality+depth score. `hypotheses`, `explanations`, `sources`
/// mirror the lock-step lists on [`adsmt_abduce::sld::Candidate`]
/// one-to-one.
///
/// rc.35.1 — both the per-hypothesis strings AND the new top-level
/// `term` field are **re-parseable SMT-LIB** (via [`term_to_smtlib`]),
/// not the engine's curried-HOL `Term` Display (`> x 0`, which has no
/// outer parens and can't be fed back to a parser). `term` is the
/// candidate's whole abduct — the conjunction of its hypotheses,
/// byte-identical to the body `(get-abduct …)` emits in its
/// `(define-fun … Bool <term>)`. So a consumer that wants to
/// back-translate a candidate (Verus's A2c) reads `term` from this same
/// ranked-JSON the list view (A2a) already parses — one parser for
/// both, per verus-fork's request.
fn abductive_candidates_json(
    ranked: &[RankedCandidate],
    consistency: Option<&[bool]>,
) -> String {
    let items: Vec<serde_json::Value> = ranked
        .iter()
        .enumerate()
        .map(|(idx, rc)| {
            let hypotheses: Vec<String> = rc
                .candidate
                .hypotheses
                .iter()
                .map(term_to_smtlib)
                .collect();
            let explanations: Vec<serde_json::Value> = rc
                .candidate
                .explanations
                .iter()
                .map(|e| match e {
                    Some(s) => serde_json::Value::String(s.clone()),
                    None => serde_json::Value::Null,
                })
                .collect();
            let sources: Vec<String> = rc.candidate.sources.clone();
            let mut obj = serde_json::json!({
                "rank":         (idx as u64) + 1,
                "score":        rc.score,
                "term":         render_abduct_body(&rc.candidate.hypotheses),
                "hypotheses":   hypotheses,
                "explanations": explanations,
                "sources":      sources,
            });
            // rc.35.1 follow-up — `consistent` is present only when
            // `(set-option :abduct-consistency true)` ran (so its absence
            // means "not checked", distinct from `false` = "proven
            // inconsistent with the assertion stack").
            if let Some(cons) = consistency {
                obj["consistent"] = serde_json::Value::Bool(cons[idx]);
            }
            obj
        })
        .collect();
    serde_json::json!({ "abductive_candidates": items }).to_string()
}

/// An escaped user name (`!!…`) in the user's spelling; every other name —
/// numerals, operators, plain symbols — verbatim.
fn user_symbol(name: &str) -> String {
    if adsmt_names::is_escaped(name) {
        adsmt_names::smtlib_user_symbol(name)
    } else {
        name.to_string()
    }
}

/// rc.35 — render a `Term` as a re-parseable SMT-LIB expression by
/// flattening the curried HOL application spine `((f a) b) → (f a b)`
/// (the engine's `Term` Display prints `f a b` *without* the outer
/// parens, which cvc5 / Verus can't re-read). Covers the
/// first-order fragment abducts live in; a `Lam` (rare in an abduct)
/// falls back to a `(lambda ((v T)) body)` form.
///
/// Names print in the USER's spelling (`adsmt_names::smtlib_user_symbol`):
/// the lexer escaped them, and this text is read by the user and spliced next
/// to the user's own source text (the delegated abduce query).
fn term_to_smtlib(t: &Term) -> String {
    use adsmt_core::TermInner;
    match t.kind() {
        TermInner::Var(v) => user_symbol(&v.name),
        TermInner::Const(c) => user_symbol(&c.name),
        TermInner::App(_, _) => {
            // Collect the spine: walk left through `App` heads,
            // accumulating args, until a non-App head remains.
            let mut args: Vec<&Term> = Vec::new();
            let mut head = t;
            while let TermInner::App(f, x) = head.kind() {
                args.push(x);
                head = f;
            }
            args.reverse();
            let rendered: Vec<String> = args.iter().map(|a| term_to_smtlib(a)).collect();
            format!("({} {})", term_to_smtlib(head), rendered.join(" "))
        }
        TermInner::Lam(v, body) => {
            format!(
                "(lambda (({} {})) {})",
                user_symbol(&v.name),
                v.ty,
                term_to_smtlib(body)
            )
        }
    }
}

/// #401 — render the `--aot-load` prelude as a SELF-CONTAINED SMT-LIB prefix
/// (`declare-sort` / `declare-const` / `declare-fun` lines + one `(assert …)`
/// per prelude axiom) that every delegated query prepends, so the delegation
/// backend decides the same constraint set the native engine restored from
/// the bank. Returns `None` — the caller then arms the delegated-`Sat`
/// downgrade instead — when any assertion carries a construct this renderer
/// cannot reproduce faithfully: an unrecognized `Const` head (a datatype
/// constructor would need its `declare-datatypes`, which the bank does not
/// carry; a BV literal its `(_ BitVec n)` sort), a `Lam` outside the
/// `∀`/`∃` binder shape, or a polymorphic/higher-order sort. Abstaining is
/// sound in both directions: without the fold the delegation sees a strict
/// SUBSET of the constraints, so its `Unsat` still transfers and its `Sat`
/// is gated to `Unknown`. (If the live session re-declares a folded symbol,
/// the doubled `declare-fun` makes the delegated script error out and the
/// delegation returns `None` — fail-safe, never a wrong verdict.)
fn prelude_to_smtlib(assertions: &[(Term, Option<String>)]) -> Option<String> {
    use adsmt_core::TermInner;
    use std::collections::{BTreeMap, BTreeSet};
    use std::fmt::Write as _;

    /// The interpreted heads the native parser builds as `Const` terms; they
    /// pass through verbatim. ANY other non-literal `Const` aborts the fold.
    fn interpreted(name: &str) -> bool {
        matches!(
            name,
            "true"
                | "false"
                | "="
                | "distinct"
                | "not"
                | "and"
                | "or"
                | "=>"
                | "xor"
                | "ite"
                | "+"
                | "-"
                | "*"
                | "div"
                | "mod"
                | "abs"
                | "/"
                | "to_real"
                | "to_int"
                | "is_int"
                | "<"
                | "<="
                | ">"
                | ">="
        )
    }

    /// A numeric-literal `Const` name (`5`, `3.5`, the parser-internal
    /// `int:5`), rendered without the internal prefix.
    fn numeral(name: &str) -> Option<String> {
        let n = name.strip_prefix("int:").unwrap_or(name);
        let ok = !n.is_empty()
            && n.chars().next().is_some_and(|c| c.is_ascii_digit())
            && n.chars().all(|c| c.is_ascii_digit() || c == '.');
        if ok {
            return Some(n.to_string());
        }
        // a negative literal needs the SMT-LIB `(- 5)` spelling.
        let mag = name.strip_prefix('-')?;
        let ok = !mag.is_empty() && mag.chars().all(|c| c.is_ascii_digit() || c == '.');
        ok.then(|| format!("(- {mag})"))
    }

    /// An atomic (non-function, monomorphic) sort name, recorded for the
    /// `declare-sort` emission. BV sorts (`BV<w>`) would need the indexed
    /// `(_ BitVec w)` spelling — out of the fold's fragment.
    fn atomic_sort(ty: &adsmt_core::Type, sorts: &mut BTreeSet<String>) -> Option<String> {
        if ty.is_fun() {
            return None;
        }
        match ty {
            adsmt_core::Type::Const(c) if !c.name.starts_with("BV<") => {
                sorts.insert(c.name.clone());
                Some(c.name.clone())
            }
            _ => None,
        }
    }

    fn render(
        t: &Term,
        bound: &mut Vec<String>,
        decls: &mut BTreeMap<String, adsmt_core::Type>,
        sorts: &mut BTreeSet<String>,
    ) -> Option<String> {
        match t.kind() {
            TermInner::Var(v) => {
                if !bound.iter().any(|b| b == &v.name) {
                    match decls.get(&v.name) {
                        Some(prev) if *prev != v.ty => return None, // same name, two types
                        Some(_) => {}
                        None => {
                            decls.insert(v.name.clone(), v.ty.clone());
                        }
                    }
                }
                Some(v.name.clone())
            }
            TermInner::Const(c) => {
                if interpreted(&c.name) {
                    return Some(c.name.clone());
                }
                numeral(&c.name) // anything else (ctor / BV / theory-internal) → abstain
            }
            TermInner::App(..) => {
                let mut args: Vec<&Term> = Vec::new();
                let mut head = t;
                while let TermInner::App(f, x) = head.kind() {
                    args.push(x);
                    head = f;
                }
                args.reverse();
                // the HOL binder shape `forall/exists (λv. body)` → the
                // SMT-LIB binder (nested binders recurse through the body).
                if let TermInner::Const(c) = head.kind()
                    && matches!(c.name.as_str(), "forall" | "exists")
                    && args.len() == 1
                    && let TermInner::Lam(v, body) = args[0].kind()
                {
                    let sort = atomic_sort(&v.ty, sorts)?;
                    bound.push(v.name.clone());
                    let b = render(body, bound, decls, sorts);
                    bound.pop();
                    return Some(format!("({} (({} {sort})) {})", c.name, v.name, b?));
                }
                let h = render(head, bound, decls, sorts)?;
                let mut parts = Vec::with_capacity(args.len());
                for a in &args {
                    parts.push(render(a, bound, decls, sorts)?);
                }
                Some(format!("({h} {})", parts.join(" ")))
            }
            // a lambda outside the quantifier shape is higher-order — abstain.
            TermInner::Lam(..) => None,
        }
    }

    let mut decls = BTreeMap::new();
    let mut sorts = BTreeSet::new();
    let mut asserts = String::new();
    for (t, _qid) in assertions {
        let mut bound = Vec::new();
        let r = render(t, &mut bound, &mut decls, &mut sorts)?;
        let _ = writeln!(asserts, "(assert {r})");
    }
    // symbol declarations (BTree order — deterministic output).
    let mut decl_lines = String::new();
    for (name, ty) in &decls {
        if ty.is_fun() {
            let mut doms = Vec::new();
            let mut cur = ty.clone();
            while let Some((d, c)) = cur.dest_fun() {
                doms.push(atomic_sort(&d, &mut sorts)?);
                cur = c;
            }
            let cod = atomic_sort(&cur, &mut sorts)?;
            let _ = writeln!(decl_lines, "(declare-fun {name} ({}) {cod})", doms.join(" "));
        } else {
            let s = atomic_sort(ty, &mut sorts)?;
            let _ = writeln!(decl_lines, "(declare-const {name} {s})");
        }
    }
    let mut out = String::new();
    for s in &sorts {
        if !matches!(s.as_str(), "Int" | "Real" | "Bool") {
            let _ = writeln!(out, "(declare-sort {s} 0)");
        }
    }
    out.push_str(&decl_lines);
    out.push_str(&asserts);
    Some(out)
}

/// rc.35.1 — `TheoryAbduct` makes the cvc5 `(get-abduct)` invariant a
/// **type**. Its only constructor, [`TheoryAbduct::verified`], performs
/// BOTH the `F ∧ H ⊨ G` entailment check and the `SAT(F ∧ H)`
/// consistency check against the live assertion stack; the fields are
/// private to this module, so an *unverified* theory abduct is
/// unrepresentable. That turns the vacuous-abduct hazard — an
/// inconsistent `H` that entails `G` only vacuously — into a
/// compile-time impossibility on this path, rather than a discipline a
/// future edit could forget. (The module is a descendant of the crate
/// root, so it can call `Driver`'s private `entails_under_theory` /
/// `abduct_is_consistent` checks.)
mod abduct {
    use std::collections::HashMap;

    use super::{Driver, RankedCandidate, Term};

    pub struct TheoryAbduct {
        hypotheses: Vec<Term>,
        explanations: Vec<Option<String>>,
        sources: Vec<String>,
    }

    impl TheoryAbduct {
        /// The ONLY constructor. `Some(_)` iff `F ∧ H ⊨ G`
        /// (`entails_under_theory`: `F ∧ H ∧ ¬G` UNSAT) AND `SAT(F ∧ H)`
        /// (`abduct_is_consistent`) both hold — the full cvc5
        /// `(get-abduct A φ)` contract. Entailment is checked first
        /// (short-circuits the common non-entailing subset in one
        /// check-sat); consistency only for the entailing ones (an
        /// inconsistent `H` entails `G` vacuously, so this is what drops
        /// the vacuous abducts).
        pub fn verified(
            driver: &mut Driver,
            hypotheses: Vec<Term>,
            explanations: Vec<Option<String>>,
            sources: Vec<String>,
            neg_goal: &Term,
            history: &str,
        ) -> Option<Self> {
            if driver.entails_under_theory(&hypotheses, neg_goal, history)
                && driver.abduct_is_consistent(&hypotheses, history)
            {
                Some(Self { hypotheses, explanations, sources })
            } else {
                None
            }
        }

        /// Lower a verified abduct into a `RankedCandidate` for emission.
        ///
        /// P3 (weighted abduction) — the score is now the SAME
        /// [`adsmt_abduce::rank::candidate_cost`] the SLD path's
        /// `rank_candidates_weighted` uses (`Σ weight(h) + 0.001*depth`,
        /// `weights` keyed by declared-abducible pattern), not a raw
        /// `combo.len()` cardinality count — this is the "one weighted
        /// cost function" both scoring paths now route through. With an
        /// empty (or all-default-1.0) `weights` table this is numerically
        /// identical to `combo.len() as f64` for every candidate here (one
        /// hypothesis per originating vocabulary index, so
        /// `hypotheses.len() == combo.len()` always), plus the same
        /// `0.001*depth` tiebreak `rank_candidates` already applied
        /// elsewhere — see `abduce_theory`'s call site for why adding
        /// that tiebreak (and the now-explicit sort by score) doesn't
        /// change the unweighted order.
        pub fn into_ranked(self, weights: &HashMap<Term, f64>) -> RankedCandidate {
            let candidate = adsmt_abduce::sld::Candidate {
                hypotheses: self.hypotheses,
                explanations: self.explanations,
                sources: self.sources,
            };
            let score = adsmt_abduce::rank::candidate_cost(&candidate, weights);
            RankedCandidate { candidate, score }
        }
    }
}

/// Does the session buffer `F` assert any quantifier?  Used by
/// [`Driver::decide_fh`] to decide whether a native `sat` is authoritative: on
/// the quantifier-free fragment native is complete, but over a quantified `F`
/// (the verus prelude's `:pattern` definition axioms) native is an incomplete
/// quantifier engine and a `sat` may be spurious, so the abduce check defers to
/// OxiZ.  A crude substring scan is intentional: a false positive (e.g. a symbol
/// literally named `forall`) only costs an extra, sound OxiZ confirmation.
fn history_has_quantifier(history: &str) -> bool {
    history.contains("forall") || history.contains("exists")
}

/// rc.36 — the head symbol of a top-level SMT-LIB command (the first
/// symbol after the opening paren), e.g. `declare-fun` from
/// `(declare-fun Add (Int Int) Int)`. `None` for a malformed / empty
/// form.
fn command_head(cmd: &str) -> Option<&str> {
    let s = cmd.trim_start().strip_prefix('(')?.trim_start();
    let end = s
        .find(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .unwrap_or(s.len());
    let head = &s[..end];
    (!head.is_empty()).then_some(head)
}

/// rc.36 — `history` with the adsmt-specific abductive commands removed,
/// so it replays cleanly through OxiZ (which errors on
/// `(declare-abducible …)` / `(abduce …)` / `(get-abduct …)` /
/// `(get-abduct-next)` and the `:abduct-*` options — and `oxiz_inproc`
/// aborts the whole delegation on the first such error). Every *standard*
/// command is kept — declarations, asserts (including the quantified
/// `:pattern` axioms), `set-logic` — so the result is the session's `F`
/// exactly as OxiZ should see it.
fn strip_abductive_commands(history: &str) -> String {
    let mut out = String::with_capacity(history.len());
    for cmd in split_top_level_sexprs(history) {
        let head = command_head(cmd);
        // (a) The abductive surface itself (re-asserting it would either be a
        // parse error for OxiZ or re-enter the abductive search).
        let drop_abductive = matches!(
            head,
            Some("declare-abducible" | "abduce" | "get-abduct" | "get-abduct-next")
        ) || (head == Some("set-option") && cmd.contains(":abduct-"));
        // (b) The session's prior INTERACTIVE query/output commands. `decide_fh`
        // delegates `F ∧ H ∧ ¬G` by reconstructing the assertion context `F`
        // from `history` and appending its OWN single terminal `(check-sat)`.
        // The session's earlier `(check-sat)` / `(get-*)` calls are NOT part of
        // `F` — and replaying a prior in-scope `(check-sat)` is the trigger for a
        // theory-state residual: when the abduce runs mid-session (the streaming
        // verus driver feeds commands one at a time, so `history` ends inside an
        // OPEN `(push)` scope rather than the whole balanced file), the prior
        // failed-query `(check-sat)` executes inside that still-open scope and
        // leaks EUF/arith state into the appended entailment/consistency solve →
        // spurious `unsat` → a non-entailing candidate (e.g. `(>= x! 0)`) wrongly
        // "entails" `(= x! 0)`. Batch (`lu-smt FILE`) escaped it at the time only
        // because its pre-#397 whole-file history was push/pop-balanced, so the
        // appended check ran at top level (post-#397 the file path feeds the same
        // per-command prefix as streaming, so the strip carries both). Stripping
        // these query/output commands makes the delegated
        // query feed-independent (streaming ≡ batch) AND faster (no wasted
        // intermediate solves). They never modify `F`, so dropping them is sound.
        let drop_interactive = matches!(
            head,
            Some(
                "check-sat"
                    | "check-sat-assuming"
                    | "get-model"
                    | "get-value"
                    | "get-info"
                    | "get-unsat-core"
                    | "get-unsat-assumptions"
                    | "get-proof"
                    | "get-assignment"
                    | "get-option"
                    | "echo"
                    | "exit"
            )
        );
        if !drop_abductive && !drop_interactive {
            out.push_str(cmd);
            out.push('\n');
        }
    }
    out
}

/// Drop the **negated-goal** assertion from a reconstructed history, leaving the
/// in-scope assumptions `H` alone. Verus's adsmt emit path tags it
/// `(assert (! <¬G> :goal-negation))` (the verus-fork goal-isolation Phase 0),
/// so the linter can isolate `H` precisely — the flattened goal is otherwise an
/// unmarked `(assert …)` indistinguishable from a hypothesis. Used by the
/// vacuity lint ([`Driver::lint_vacuity`]) to decide `SAT(H)`.
fn strip_goal_negation(history: &str) -> String {
    let mut out = String::with_capacity(history.len());
    for cmd in split_top_level_sexprs(history) {
        let is_goal = command_head(cmd) == Some("assert") && cmd.contains(":goal-negation");
        if !is_goal {
            out.push_str(cmd);
            out.push('\n');
        }
    }
    out
}

/// Per-subset native-solve budget for the theory-aware abduce search
/// ([`Driver::decide_fh`]). The native engine is an incomplete quantifier
/// solver, so over a quantified prelude its per-subset check churns to
/// `unknown`; this caps each one (regardless of an unlimited session `:rlimit`)
/// so the bounded search cannot hang. 300 ms gives an easy ground/QF subset
/// room to refute outright while keeping the worst case bounded.
const ABDUCE_NATIVE_DEADLINE_US: u64 = 300_000;

/// Global wall-clock budget for one theory-aware abduce search
/// ([`Driver::abduce_theory`]). A hard backstop so the whole subset sweep — up
/// to `MAX_ABDUCT_SUBSETS` subsets, each an SMT solve over the full prelude,
/// possibly delegated to OxiZ — always terminates with whatever abducts it has
/// found, never an unbounded hang, even when the session `:rlimit` is `0`
/// (unlimited). Generous enough that the early (small, strongest) subsets — the
/// ones most likely to be the answer — are reached first.
const ABDUCE_GLOBAL_BUDGET_US: u64 = 20_000_000;

/// rc.35.1 — is the sorted index list `small` a subset of the sorted
/// index list `big`? Used by `abduce_theory`'s minimality pruning (skip
/// any subset that is a superset of an already-found minimal abduct).
fn is_index_subset(small: &[usize], big: &[usize]) -> bool {
    let mut j = 0;
    for &x in small {
        while j < big.len() && big[j] < x {
            j += 1;
        }
        if j >= big.len() || big[j] != x {
            return false;
        }
        j += 1;
    }
    true
}

/// Goal-relevance score for ranking abductive search order (rc.40,
/// verus-fork `eqvars`). The per-subset entailment check is a
/// full SMT solve over the (quantified) prelude, so only the first ~30
/// subsets fit the wall-clock budget; ranking the most goal-relevant
/// abducibles first lets the budget reach a real abduct before it bails.
/// This is a SEARCH-ORDER heuristic ONLY — every candidate still gets the
/// full entailment + consistency check, so soundness/minimality are
/// untouched. (A model-guided prune is unavailable over the verus prelude:
/// `F ∧ ¬G` is itself `unknown`, so there is no counterexample model to
/// read.) Score = `2·(# goal variables the abducible shares)` + `1` if the
/// abducible is a top-level positive equality, since an equality is the
/// strongest entailment driver (it collapses terms — e.g. `(= x! y!)`
/// discharges `(= (Sub x! y!) 0)` against the prelude's `Sub x y = x − y`).
fn abduct_goal_relevance(pattern: &Term, goal_vars: &std::collections::HashSet<String>) -> i64 {
    let shared = pattern
        .free_vars()
        .iter()
        .filter(|v| goal_vars.contains(v.name.as_str()))
        .map(|v| v.name.clone())
        .collect::<std::collections::HashSet<_>>()
        .len() as i64;
    let top_eq = term_to_smtlib(pattern).starts_with("(= ");
    2 * shared + i64::from(top_eq)
}

/// rc.35.1 — advance `combo` (a strictly-increasing length-`k` index
/// list over `0..n`) to the next combination in lexicographic order.
/// Returns `false` when the last combination has been passed. `k == 0`
/// has a single (empty) combination, so this returns `false` for it.
fn next_index_combination(combo: &mut [usize], n: usize) -> bool {
    let k = combo.len();
    if k == 0 {
        return false;
    }
    let mut i = k - 1;
    loop {
        if combo[i] != i + n - k {
            combo[i] += 1;
            for j in (i + 1)..k {
                combo[j] = combo[j - 1] + 1;
            }
            return true;
        }
        if i == 0 {
            return false;
        }
        i -= 1;
    }
}

/// rc.35 — render an abduct candidate's hypothesis set as the body of a
/// cvc5 `(define-fun <name> () Bool <body>)`: a lone hypothesis, an
/// empty set as `true`, otherwise their conjunction `(and …)`. Each
/// hypothesis goes through [`term_to_smtlib`] so the result re-parses.
fn render_abduct_body(hyps: &[Term]) -> String {
    match hyps {
        [] => "true".to_string(),
        [h] => term_to_smtlib(h),
        many => {
            let parts: Vec<String> = many.iter().map(term_to_smtlib).collect();
            format!("(and {})", parts.join(" "))
        }
    }
}

/// rc.35 — emit one cvc5-shaped abduct line: `(define-fun <name> ()
/// Bool <body>)` for a candidate, or `(fail)` when there is none.
fn emit_abduct_define_fun(name: &str, candidate: Option<&RankedCandidate>) {
    match candidate {
        Some(rc) => {
            println!(
                "(define-fun {} () Bool {})",
                adsmt_names::smtlib_user_symbol(name),
                render_abduct_body(&rc.candidate.hypotheses)
            );
        }
        None => println!("(fail)"),
    }
}

/// Parse a numeric `(set-option :key VALUE)` payload into a `u64`.
/// `VALUE` may arrive as `SExpr::Numeric` (the lexer's normal
/// classification) or as a plain `SExpr::Symbol` for callers that
/// don't run through the numeric tokenizer (verus's
/// `air::emitter` builds the payload as a symbol).  Returns `None`
/// when the value isn't a non-negative decimal — the caller
/// silently ignores the option in that case, matching SMT-LIB
/// v2 § 3.9.1's "unrecognised value" semantics.
fn parse_numeric_option(value: &SExpr) -> Option<u64> {
    let raw = match value {
        SExpr::Numeric(n) => n.as_str(),
        SExpr::Symbol(s) => s.as_str(),
        _ => return None,
    };
    raw.parse::<u64>().ok()
}

#[derive(Clone, Debug)]
enum LastStatus {
    Sat,
    Unsat,
    Unknown,
    Abductive,
}

impl LastStatus {
    fn label(&self) -> &'static str {
        match self {
            LastStatus::Sat => "sat",
            LastStatus::Unsat => "unsat",
            LastStatus::Unknown => "unknown",
            LastStatus::Abductive => "abductive",
        }
    }
    fn exit_code(&self) -> u8 {
        match self {
            LastStatus::Sat => 0,
            LastStatus::Unsat => 1,
            LastStatus::Unknown => 2,
            LastStatus::Abductive => 3,
        }
    }
}

enum DispatchResult {
    Continue,
    CheckSat(LastStatus),
    Exit,
    Error(u8, String),
}

struct DriverConfig {
    strict_commands: bool,
    no_autodeclare: bool,
    /// §3.4 GF(2) Gröbner-basis plugin config supplied at CLI
    /// startup.  `None` leaves the plugin unregistered; `Some(cfg)`
    /// routes through `Solver::with_finite_field` so the plugin is
    /// live before the first SMT-LIB command runs.  Mid-session
    /// `(set-option :finite-field-* ...)` updates the same plugin
    /// instance via `Solver::finite_field_mut`; if no plugin was
    /// registered at startup, the first such option auto-registers
    /// it with default knobs (see `ensure_finite_field_registered`).
    finite_field: Option<adsmt_theory_finite_field::FiniteFieldConfig>,
    /// §3.1.B AOT bake mode.  When `true`, the driver records every
    /// `(assert …)` into its `assertions` ledger as usual but
    /// `(check-sat)` (and `(check-sat-assuming …)`) becomes a no-op
    /// that does not run the engine.  The caller (CLI main) reads
    /// the resulting ledger after EOF and emits the `.luart`
    /// artifact via `bake_to_path`.
    aot_bake: bool,
    /// `--emit-cert PATH` — write each unsat cert to this single path
    /// (last one wins).
    emit_cert: Option<std::path::PathBuf>,
    /// `--emit-cert-dir DIR` — write each unsat cert as
    /// `<DIR>/<seq>.cert.<ext>`.
    emit_cert_dir: Option<std::path::PathBuf>,
    /// Encoding for the `--emit-cert*` outputs.
    emit_cert_wire: adsmt_emit_contract::Wire,
}

/// Recognised `set-option` keys. The presence of a key in this map
/// only records that the user requested it; the engine reads the
/// flags on the boundary commands that actually depend on them
/// (e.g. `get-proof` consults `produce_proofs`).
#[derive(Default, Clone, Debug)]
struct Options {
    produce_models: bool,
    produce_proofs: bool,
    produce_unsat_cores: bool,
    print_success: bool,
    /// Per-`(check-sat)` wall-clock budget in microseconds.
    /// `None` means unlimited (engine runs its full Tier-1/2/3
    /// instantiation loop until either fixpoint or
    /// `QUANTIFIER_ROUNDS` exhaustion).
    ///
    /// Populated by `(set-option :rlimit N)` (Z3-extension, one
    /// "Z3-resource unit" ≈ one microsecond on a modern host —
    /// the same unit verus's `air::context::set_rlimit` calibrates
    /// against) or by `(set-option :timeout N)` (SMT-LIB hint,
    /// milliseconds, scaled up to microseconds on intake).
    /// Whichever option arrives later wins; both reset to `None`
    /// on `(reset)` / `(reset-assertions)`.
    rlimit_us: Option<u64>,
    /// rc.35.1 follow-up — `(set-option :abduct-consistency true)`.
    /// When set, the abductive surface checks each candidate `H` for
    /// **consistency with the assertion stack** `F` (`SAT(F ∧ H)`,
    /// engine-side, one `check-sat` per candidate) — the true cvc5
    /// `(get-abduct)` semantics (`F ∧ H ⊨ G` AND `SAT(F ∧ H)`), not
    /// just the derivation `H ⊢ G`. Without it a vacuous abduct
    /// (inconsistent with `F`) would entail the goal and pass a
    /// downstream re-check, surfacing a misleading suggestion like
    /// `requires x > 0 ∧ x < 0`. `(abduce)` then tags each candidate
    /// with a `consistent` JSON field (consumer filters/dims);
    /// `(get-abduct)` / `(get-abduct-next)` drop the inconsistent ones
    /// (no JSON field on the `(define-fun …)` form). Default off keeps
    /// the cheap derivation-only mode.
    abduct_consistency: bool,
    /// rc.35.1 follow-up — `(set-option :abduct-theory true)`. When set,
    /// the abductive **search** uses the SMT theory solver instead of the
    /// default syntactic SLD / α-match: it finds a minimal conjunction
    /// `H` of the *declared abducibles* such that `F ∧ H ⊨ G` under the
    /// theory (e.g. `x>0 ∧ y>0 ⊨ x+y>0`, which SLD can't see). It is
    /// `F ∧ H ∧ ¬G` UNSAT (the dual of the `:abduct-consistency`
    /// `SAT(F ∧ H)` check), and the search also requires `SAT(F ∧ H)`
    /// (an inconsistent `H` entails `G` vacuously), so this single flag
    /// yields the full cvc5 `(get-abduct)` contract — `F ∧ H ⊨ G` AND
    /// `SAT(F ∧ H)`. Closed-vocabulary (over the declared abducibles),
    /// not open term synthesis. Default off keeps the cheap SLD search
    /// (which also covers the Horn-rule-base goals the theory search,
    /// reasoning only over `F`, cannot).
    abduct_theory: bool,
    /// `(set-option :lint true)` / `--lint`. Enables the advisory
    /// **unsoundness/vacuity linter** — a pure OBSERVER behind the soundness
    /// firewall (it consumes only already-trusted verdicts and reports on a side
    /// channel; it never changes a sat/unsat result). Default **off**, so the
    /// un-opted (verus hot) path is byte-identical and pays nothing. Currently
    /// fires `LINT-VAC` (vacuous context): when an obligation discharges (the
    /// solver returns `unsat`), it independently checks whether the in-scope
    /// assumptions `H` (the obligation minus the `:goal-negation`-tagged goal)
    /// are *themselves* unsatisfiable — i.e. the obligation passed **vacuously**
    /// (a false precondition / contradictory invariant / `requires false`).
    /// `Info`/soft: intentional vacuity (dead branches) is common, so it is a
    /// neutral note attributed to the solver, never a hard "your spec is broken".
    lint: bool,
}

/// rc.35.1 — the abductive search strategy, derived **once** from the
/// `:abduct-theory` / `:abduct-consistency` options so the dispatch is a
/// single total `match` rather than scattered bool gates (the old
/// `if abduct_theory … else …` + `check = consistency && !theory`). The
/// "theory subsumes consistency" relationship lives in exactly one place
/// — [`Options::abduct_mode`] — and a future mode is a `match` arm the
/// compiler forces every dispatch to handle.
enum AbductMode {
    /// Syntactic SLD / α-match + Horn (default). Cheap; no theory check.
    Sld,
    /// SLD search, then a `SAT(F ∧ H)` consistency pass that annotates
    /// `(abduce)` candidates / drops `(get-abduct)` ones
    /// (`:abduct-consistency`).
    SldConsistent,
    /// Theory-entailment search (`:abduct-theory`): `F ∧ H ⊨ G` over the
    /// declared abducibles. Consistency is intrinsic (an inconsistent
    /// `H` entails `G` vacuously), so this mode subsumes — and therefore
    /// ignores — `:abduct-consistency`.
    Theory,
}

impl Options {
    fn abduct_mode(&self) -> AbductMode {
        match (self.abduct_theory, self.abduct_consistency) {
            (true, _) => AbductMode::Theory,
            (false, true) => AbductMode::SldConsistent,
            (false, false) => AbductMode::Sld,
        }
    }
}

/// rc.36 — the verdict of an abduce-internal `F ∧ extra` decision
/// (`Driver::decide_fh`): native first, OxiZ delegation on `Unknown`.
/// A three-valued result so the caller can distinguish "proven unsat"
/// (drop / entails) from "couldn't decide" (keep / not-entails).
enum FhVerdict {
    Sat,
    Unsat,
    Unknown,
}

/// Sort + function registry for `declare-sort` / `declare-fun` /
/// `define-fun`. Keeps the CLI self-contained: no upstream
/// `Solver` API change is required to validate sort references at
/// `declare-const` / `assert` boundaries.
#[derive(Default)]
struct SymbolRegistry {
    /// `declare-sort NAME ARITY` entries. `Bool`, `Int`, `Real` are
    /// pre-installed so user scripts can refer to them directly.
    sorts: HashMap<String, u32>,
    /// `declare-datatype(s)` declarations, in declaration order. Kept
    /// so the certificate can carry the declaration context
    /// (constraint (1) rule 1): constructor arities and selector names
    /// cannot be recovered by scanning terms.
    datatypes: Vec<adsmt_cert::canonical::DatatypeDecl>,
    /// `declare-fun` / `define-fun` signatures. Body is recorded
    /// for `define-fun` so future passes can inline; the v1.0 CLI
    /// keeps the body verbatim and lets `convert_expr` see the
    /// already-defined symbol.
    funs: HashMap<String, FunSig>,
}

#[derive(Clone, Debug)]
struct FunSig {
    /// `(<name> <sort>)` parameter sub-S-exprs in declaration order;
    /// used by the `define-fun` inliner.
    params: Vec<SExpr>,
    /// Return sort (`SExpr` form). Resolved against the registry at
    /// declaration time to build the curried `Type::fun(...)` that
    /// goes into the symbol table; retained on the side so
    /// `get-model` can render the result sort for `define-fun NAME ()
    /// SORT VALUE` entries.
    result: SExpr,
    /// `None` for `declare-fun`, `Some(body)` for `define-fun`. The
    /// body is substituted into call sites at `assert` time.
    body: Option<SExpr>,
}

impl SymbolRegistry {
    fn new() -> Self {
        let mut sorts = HashMap::new();
        sorts.insert("Bool".to_string(), 0);
        sorts.insert("Int".to_string(), 0);
        sorts.insert("Real".to_string(), 0);
        Self {
            sorts,
            funs: HashMap::new(),
            datatypes: Vec::new(),
        }
    }
}

struct Driver {
    solver: Solver,
    symbols: SymbolTable,
    options: Options,
    registry: SymbolRegistry,
    cfg: DriverConfig,
    /// Cached certificate from the most recent `(check-sat)` whose
    /// verdict was `unsat`. Consumed by `(get-proof)`.
    last_cert: Option<adsmt_cert::Certificate>,
    /// Cached engine result for the most recent `(check-sat)`.
    /// Consumed by `(get-model)` / `(get-unsat-core)`.
    last_result: Option<SatResult>,
    /// Assertion ledger — every `assert`ed term, in order, so
    /// `(get-unsat-core)` can format the participants and
    /// `(get-model)` has the free-variable set to enumerate over.
    assertions: Vec<Term>,
    /// `:qid` attribute lifted from the assertion's `(! body :qid
    /// …)` annotation, parallel-indexed with `assertions`.  Plain
    /// `(assert body)` forms (no annotation) store `None`.  Consumed
    /// by the `--aot-bake` path so the `.luart` v0 artifact can
    /// preserve the per-axiom `qid` per the verus-fork ack §8.4 of
    /// the §3.1 counter-proposal.
    assertion_qids: Vec<Option<String>>,
    /// `(check-sat)` sequence number, for `--emit-cert-dir` file
    /// naming.
    check_sat_seq: usize,
    /// rc.35 — the cvc5 `(get-abduct …)` cursor: the abduct name + the
    /// ranked candidate set from the last `(get-abduct …)`, plus the
    /// index of the next candidate `(get-abduct-next)` will emit.
    /// `None` until a `(get-abduct …)` runs; reset on `(reset)` /
    /// `(reset-assertions)`.
    abduct_cursor: Option<AbductCursor>,
    /// rc.35.1 follow-up — the declared abducible vocabulary, kept
    /// CLI-side (parallel to `Solver::register_abducible`) so the
    /// `:abduct-theory` search can enumerate subsets of it. The
    /// `Solver`'s `AbducibleSet` has no public iterator, and the SLD
    /// path doesn't need one; the theory search does. Reset on
    /// `(reset)` / `(reset-assertions)`.
    declared_abducibles: Vec<adsmt_abduce::Abducible>,
    /// Which assertions carried the `(! … :goal-negation)` tag (the verus-fork
    /// goal-isolation Phase 0), parallel-indexed with `assertions`. The CAS
    /// delegation uses this to split the sequent into hypotheses `H` and the
    /// negated goal `¬G` — recovering the positive goal `G` to classify.
    assertion_goal_neg: Vec<bool>,
    /// Set once a user `(pop)` has removed assertions from the solver's scope
    /// WITHOUT truncating the flat `assertions` ledger (which push/pop does not
    /// track). While `true`, the ledger may hold out-of-scope assertions, so CAS
    /// delegation — which reads `H` from the ledger — is DISABLED (using a popped
    /// hypothesis to discharge a goal would be unsound). Cleared by
    /// `(reset)` / `(reset-assertions)`, which re-sync the ledger to the solver.
    ledger_desynced: bool,
    /// The discovered `[cas]` manifest (from the nearest `adsmt.toml`), if the
    /// `cas` feature is on and one was found at startup. `None` ⇒ no CAS runs.
    #[cfg(feature = "cas")]
    cas_manifest: Option<adsmt_cas::manifest::CasManifest>,
    /// #401 — the AOT⇄delegation seam, folded. `Some(script)` = the
    /// `--aot-load` prelude rendered as a self-contained SMT-LIB prefix
    /// (declarations + asserts) that [`Self::delegation_history`] prepends to
    /// every delegated query, so OxiZ decides the SAME constraint set the
    /// native engine restored from the bank (delegation otherwise replays
    /// only the streamed session text — the prelude is invisible to it).
    aot_prelude_smt: Option<String>,
    /// #401 — `true` when an `--aot-load` prelude is active but could NOT be
    /// folded into [`Self::aot_prelude_smt`] (a construct
    /// [`prelude_to_smtlib`] cannot reproduce). Delegation then sees a strict
    /// SUBSET of the constraints: its `Unsat` still transfers (more
    /// constraints only shrink the model set) but its `Sat` does NOT — the
    /// delegation sites downgrade a blind delegated `Sat` to `Unknown`
    /// (the [[feedback_soundness_opaque_fallback]] asymmetry).
    aot_delegation_blind: bool,
    /// #402 — `true` when the LAST `(check-sat)`'s `unsat` came from a
    /// NON-native authority (OxiZ delegation / CAS): the native CDCL never
    /// concluded, so the §3.5.F recorder captured no terminal conflict and a
    /// full `--jit-trace-emit` of this session would be consult-INERT (the
    /// replay route derives its verdict from the event stream). The emit
    /// site falls back to the slim shape (signature + synthetic terminal),
    /// which the consult's exact-match route certifies — same trust as the
    /// live delegation (the Gap-A cert machinery covers the delegated
    /// unsat). Reset at each `(check-sat)`; set by the `record_*` overrides.
    nonnative_unsat_last: bool,
}

/// rc.35 — incremental-abduct state for cvc5 `(get-abduct-next)`.
struct AbductCursor {
    name: String,
    candidates: Vec<RankedCandidate>,
    next: usize,
}

impl Driver {
    fn new(
        cfg: DriverConfig,
        aot_prelude: Option<adsmt_aot::ReconstructedCdclPrelude>,
    ) -> Self {
        // Builder-style construction so the optional §3.4 plugin
        // registration + the §3.1.D / §3.5.C AOT prelude both
        // compose with the default theory roster before the
        // first command runs.
        let mut solver = Solver::new();
        if let Some(ff_cfg) = cfg.finite_field.clone() {
            solver = solver.with_finite_field(ff_cfg);
        }
        // Mirror the prelude into the driver's `assertions` ledger
        // (and the parallel qid table) so `(get-unsat-core)` and
        // `--audit-json` see the prelude axioms alongside the
        // per-query ones.  The `intern_external` walk that used
        // to wrap each `term.clone()` is dropped here per the
        // verus-fork rc.18 retry (c') analysis — the
        // `adsmt_aot::reconstruct` reader already installs every
        // pool entry through the canonical hash-cons chain, so
        // the post-order re-walk was redundant work on the
        // load-side hot path.
        let mut assertions: Vec<Term> = Vec::new();
        let mut assertion_qids: Vec<Option<String>> = Vec::new();
        let mut assertion_goal_neg: Vec<bool> = Vec::new();
        let mut aot_prelude_smt = None;
        let mut aot_delegation_blind = false;
        if let Some(prelude) = aot_prelude {
            for (term, qid) in &prelude.prelude.assertions {
                assertions.push(term.clone());
                assertion_qids.push(qid.clone());
                assertion_goal_neg.push(false); // prelude axioms are hypotheses, never a goal
            }
            // #401 — fold the prelude into a delegation prefix (see the field
            // docs). An empty prelude needs neither the fold nor the gate.
            if !prelude.prelude.assertions.is_empty() {
                match prelude_to_smtlib(&prelude.prelude.assertions) {
                    Some(script) => aot_prelude_smt = Some(script),
                    None => aot_delegation_blind = true,
                }
            }
            solver = solver.with_aot_cdcl(prelude);
        }
        Self {
            solver,
            symbols: SymbolTable::new(),
            options: Options::default(),
            registry: SymbolRegistry::new(),
            cfg,
            last_cert: None,
            last_result: None,
            assertions,
            assertion_qids,
            check_sat_seq: 0,
            abduct_cursor: None,
            declared_abducibles: Vec::new(),
            assertion_goal_neg,
            ledger_desynced: false,
            // Discover the CAS manifest once: an explicit `ADSMT_CAS_MANIFEST` env
            // path wins (verus `-V adsmt` points it at a project `verus.toml`
            // `[adsmt.cas]`), else walk up to the nearest `adsmt.toml` `[cas]` (like
            // Cargo). Absent ⇒ no CAS delegation.
            #[cfg(feature = "cas")]
            cas_manifest: std::env::current_dir()
                .ok()
                .and_then(|d| adsmt_cas::manifest::CasManifest::discover_or_env(&d))
                .map(|(_root, m)| m),
            aot_prelude_smt,
            aot_delegation_blind,
            nonnative_unsat_last: false,
        }
    }

    /// `history` is the session's accumulated SMT-LIB buffer (the same
    /// one the top-level `(check-sat)` delegates through OxiZ). Only the
    /// abductive commands consult it — to give their per-subset
    /// `check-sat`es the main solve's completeness (OxiZ delegation on a
    /// goal behind an axiomatized/quantified encoding) — so most arms
    /// ignore it.
    fn dispatch(&mut self, cmd: Command, pos: Position, history: &str) -> DispatchResult {
        match cmd {
            Command::SetLogic(logic) => {
                if !is_logic_supported(&logic) {
                    eprintln!(
                        "lu-smt: warning: logic '{logic}' is outside the engine's \
                         supported-logic table; accepting under `ALL` semantics"
                    );
                }
                DispatchResult::Continue
            }
            Command::SetOption { keyword, value } => {
                self.handle_set_option(&keyword, &value);
                DispatchResult::Continue
            }
            Command::SetInfo { .. } => DispatchResult::Continue,
            Command::DeclareSort { name, arity } => {
                let ty = Type::const_(&name, adsmt_core::Kind::Type);
                self.symbols.declare_sort(name.clone(), ty);
                self.registry.sorts.insert(name, arity);
                DispatchResult::Continue
            }
            Command::DeclareConst { name, sort } => match self.resolve_sort(&sort) {
                Ok(ty) => {
                    // A constant is a nullary function: it belongs in the
                    // declaration context just as much as `f` does, and a
                    // consumer that only saw terms would miss any constant
                    // the proof never mentions.
                    self.registry.funs.insert(
                        name.clone(),
                        FunSig { params: Vec::new(), result: sort.clone(), body: None },
                    );
                    self.symbols.declare(name, ty);
                    DispatchResult::Continue
                }
                Err(msg) => DispatchResult::Error(11, msg),
            },
            Command::DeclareFun {
                name,
                params,
                result,
            } => {
                if let Err(msg) = self.validate_sort_only_refs(&params, &result) {
                    return DispatchResult::Error(11, msg);
                }
                let fn_ty = match self.declare_fn_type(&params, &result) {
                    Ok(ty) => ty,
                    Err(msg) => return DispatchResult::Error(11, msg),
                };
                self.symbols.declare(name.clone(), fn_ty);
                self.registry.funs.insert(
                    name,
                    FunSig {
                        params,
                        result,
                        body: None,
                    },
                );
                DispatchResult::Continue
            }
            Command::DefineFun {
                name,
                params,
                result,
                body,
            } => {
                if let Err(msg) = self.validate_binder_refs(&params, &result) {
                    return DispatchResult::Error(11, msg);
                }
                let fn_ty = match self.define_fn_type(&params, &result) {
                    Ok(ty) => ty,
                    Err(msg) => return DispatchResult::Error(11, msg),
                };
                self.symbols.declare(name.clone(), fn_ty);
                self.registry.funs.insert(
                    name,
                    FunSig {
                        params,
                        result,
                        body: Some(body),
                    },
                );
                DispatchResult::Continue
            }
            Command::DeclareDatatype { name, group } => {
                let arity = group.params.len() as u32;
                match self.register_datatypes(vec![(name, arity)], vec![group]) {
                    Ok(()) => DispatchResult::Continue,
                    Err(msg) => DispatchResult::Error(11, msg),
                }
            }
            Command::DeclareDatatypes { sorts, groups } => {
                match self.register_datatypes(sorts, groups) {
                    Ok(()) => DispatchResult::Continue,
                    Err(msg) => DispatchResult::Error(11, msg),
                }
            }
            Command::Assert(expr) => match self.assert_expr(&expr, pos) {
                Ok(()) => DispatchResult::Continue,
                Err(msg) => DispatchResult::Error(11, msg),
            },
            Command::CheckSat => {
                // §3.1.B AOT bake mode: skip the engine entirely so
                // baking a prelude doesn't pay solve time and doesn't
                // print a verdict to stdout that downstream tooling
                // (vargo) would have to filter out.
                if self.cfg.aot_bake {
                    return DispatchResult::Continue;
                }
                // Map the configured `:rlimit` / `:timeout` budget
                // (if any) to an absolute wall-clock deadline.  The
                // solver short-circuits the instantiation loop as
                // soon as the deadline lapses and returns Unknown
                // with `:reason-unknown "rlimit exceeded"`.
                let deadline = self.options.rlimit_us.map(|us| {
                    std::time::Instant::now() + std::time::Duration::from_micros(us)
                });
                let r = self.solver.check_sat_with_deadline(deadline);
                let status = self.record_result(r);
                // Advisory linter (observer-only; no-op unless `:lint`): on a
                // discharged obligation, note if it passed vacuously. Runs AFTER
                // record_result and leaves `status` unchanged.
                self.lint_vacuity(&status, history);
                DispatchResult::CheckSat(status)
            }
            Command::CheckSatAssuming(assumptions) => {
                // Spec-compliant: push a fresh scope, assert each
                // assumption literal, run check-sat, then pop. The
                // engine's state outside this command is unchanged.
                self.solver.push();
                let snapshot = self.assertions.len();
                let mut convert_err: Option<String> = None;
                for lit in &assumptions {
                    let expanded = inline_defines(lit, &self.registry);
                    if !self.cfg.no_autodeclare {
                        autodeclare_bools(&expanded, &mut self.symbols);
                    }
                    match convert_expr(&expanded, &self.symbols) {
                        Ok(term) => {
                            if term.type_of() != Type::bool_() {
                                convert_err = Some(format!(
                                    "check-sat-assuming literal is not Bool (got {})",
                                    term.type_of()
                                ));
                                break;
                            }
                            self.solver.assert(term.clone());
                            self.assertions.push(term);
                            self.assertion_qids.push(None);
                            self.assertion_goal_neg.push(false); // assuming-literals are not the goal
                        }
                        Err(e) => {
                            convert_err = Some(e.to_string());
                            break;
                        }
                    }
                }
                if let Some(msg) = convert_err {
                    self.solver.pop(1);
                    self.assertions.truncate(snapshot);
                    self.assertion_qids.truncate(snapshot);
                    self.assertion_goal_neg.truncate(snapshot);
                    return DispatchResult::Error(11, msg);
                }
                if self.cfg.aot_bake {
                    self.solver.pop(1);
                    self.assertions.truncate(snapshot);
                    self.assertion_qids.truncate(snapshot);
                    self.assertion_goal_neg.truncate(snapshot);
                    return DispatchResult::Continue;
                }
                let r = self.solver.check_sat();
                let status = self.record_result(r);
                self.solver.pop(1);
                self.assertions.truncate(snapshot);
                self.assertion_qids.truncate(snapshot);
                DispatchResult::CheckSat(status)
            }
            Command::GetProof => {
                match &self.last_cert {
                    Some(cert) => print!("{}", adsmt_cert::emit_certificate(cert)),
                    None => println!(
                        "(error \"get-proof: no certificate available — the last (check-sat) verdict did not produce one\")"
                    ),
                }
                DispatchResult::Continue
            }
            Command::GetModel => {
                self.emit_get_model();
                DispatchResult::Continue
            }
            Command::GetUnsatCore => {
                self.emit_get_unsat_core();
                DispatchResult::Continue
            }
            Command::GetInfo(keyword) => {
                self.emit_get_info(&keyword);
                DispatchResult::Continue
            }
            Command::Push(n) => {
                for _ in 0..n {
                    self.solver.push();
                }
                DispatchResult::Continue
            }
            Command::Pop(n) => {
                self.solver.pop(n);
                // The flat `assertions` ledger is NOT scoped by push/pop, so after a
                // pop it may hold assertions no longer in the solver's scope. Mark the
                // ledger desynced → CAS delegation (which reads its hypotheses from
                // the ledger) is disabled until a `(reset)` re-syncs it.
                if n > 0 {
                    self.ledger_desynced = true;
                }
                DispatchResult::Continue
            }
            Command::Reset => {
                self.solver.reset();
                self.symbols = SymbolTable::new();
                self.registry = SymbolRegistry::new();
                self.options = Options::default();
                self.last_cert = None;
                self.last_result = None;
                self.assertions.clear();
                self.assertion_qids.clear();
                self.assertion_goal_neg.clear();
                self.ledger_desynced = false; // ledger emptied ⇒ back in sync with the solver
                self.abduct_cursor = None;
                self.declared_abducibles.clear();
                DispatchResult::Continue
            }
            Command::ResetAssertions => {
                self.solver.reset();
                self.last_cert = None;
                self.last_result = None;
                self.assertions.clear();
                self.assertion_qids.clear();
                self.assertion_goal_neg.clear();
                self.ledger_desynced = false; // ledger emptied ⇒ back in sync with the solver
                self.abduct_cursor = None;
                self.declared_abducibles.clear();
                DispatchResult::Continue
            }
            Command::Exit => DispatchResult::Exit,
            Command::Echo(msg) => {
                // SMT-LIB v2.6 § 4.2.4 — print the literal verbatim
                // on its own line. The string we received from the
                // parser has already been unquoted; front-ends that
                // use this as a sentinel (Verus's `SmtProcess`)
                // expect the raw payload, not a re-quoted form.
                println!("{}", msg);
                DispatchResult::Continue
            }
            Command::DeclareAbducible { pattern, explanation, weight } => {
                match self.declare_abducible(&pattern, explanation.as_deref(), weight) {
                    Ok(()) => DispatchResult::Continue,
                    Err(e) => self.recoverable_command_error("declare-abducible", e),
                }
            }
            Command::Abduce { name, goal } => {
                match self.run_abduce(name.as_deref(), &goal, history) {
                    Ok(()) => DispatchResult::Continue,
                    Err(e) => self.recoverable_command_error("abduce", e),
                }
            }
            Command::GetAbductNext => {
                self.emit_next_abduct();
                DispatchResult::Continue
            }
            Command::Raw(s) => {
                if self.cfg.strict_commands {
                    DispatchResult::Error(13, format!("unknown command: {s}"))
                } else {
                    eprintln!("lu-smt: ignoring unrecognised command: {s}");
                    DispatchResult::Continue
                }
            }
        }
    }

    fn handle_set_option(&mut self, keyword: &str, value: &SExpr) {
        let truthy = matches!(value, SExpr::Symbol(s) if s == "true");
        // adsmt-parser's lexer strips the leading `:` from every
        // keyword before yielding it (sexpr.rs:131 — `':' => { i +=
        // 1; let start = i; ... }`).  The Display impl re-adds the
        // colon when printing, which is why source-level dumps
        // show `:produce-models`, but the runtime string we match
        // on here is always the bare key.
        match keyword {
            "produce-models" => self.options.produce_models = truthy,
            "produce-proofs" => self.options.produce_proofs = truthy,
            "produce-unsat-cores" => self.options.produce_unsat_cores = truthy,
            "print-success" => self.options.print_success = truthy,
            // rc.35.1 follow-up — opt into consistency-enforced
            // abduction (true cvc5 `(get-abduct)` semantics). See the
            // `Options::abduct_consistency` doc + `run_abduce`.
            "abduct-consistency" => self.options.abduct_consistency = truthy,
            // rc.35.1 follow-up — opt into theory-aware abductive search
            // (`F ∧ H ⊨ G` over the declared abducibles, not just SLD
            // α-match). See `Options::abduct_theory` + `abduce_theory`.
            "abduct-theory" => self.options.abduct_theory = truthy,
            // opt into the advisory unsoundness/vacuity linter (observer-only;
            // never changes a verdict). See `Options::lint` + `lint_vacuity`.
            "lint" => self.options.lint = truthy,
            "rlimit" => {
                // Z3-extension: `(set-option :rlimit N)` where N is
                // a resource-unit budget; one unit ≈ 1 µs on a
                // modern host, matching verus's `set_rlimit`
                // calibration (`rlimit_secs * 1_000_000`).  Zero
                // clears any prior limit.
                if let Some(units) = parse_numeric_option(value) {
                    self.options.rlimit_us =
                        if units == 0 { None } else { Some(units) };
                }
            }
            "timeout" => {
                // SMT-LIB hint, milliseconds — scale up to µs to
                // share the deadline path with `:rlimit`.  Last
                // option wins; zero clears.
                if let Some(ms) = parse_numeric_option(value) {
                    self.options.rlimit_us = if ms == 0 {
                        None
                    } else {
                        Some(ms.saturating_mul(1_000))
                    };
                }
            }
            // §3.4 GF(2) Gröbner-basis plugin runtime configuration.
            // Both keys auto-register the plugin with default knobs
            // on first use so a stream consumer that never passes
            // the corresponding `--finite-field-*` startup flag can
            // still opt in mid-session by issuing the matching
            // `(set-option ...)`.
            "finite-field-periodic" => {
                if let Some(n) = parse_numeric_option(value) {
                    self.ensure_finite_field_registered();
                    if let Some(ff) = self.solver.finite_field_mut() {
                        let mut cfg = ff.config().clone();
                        cfg.periodic_interval = n as usize;
                        ff.set_config(cfg);
                    }
                }
            }
            "finite-field-budget-exhaustion" => {
                self.ensure_finite_field_registered();
                if let Some(ff) = self.solver.finite_field_mut() {
                    let mut cfg = ff.config().clone();
                    cfg.try_at_budget_exhaustion = truthy;
                    ff.set_config(cfg);
                }
            }
            _ => {
                // SMT-LIB v2 spec § 3.9.1 — unrecognised options are
                // silently accepted (callers may consult the `:status`
                // info command after, which lu-smt also accepts as a
                // no-op).
            }
        }
    }

    /// If no `FiniteFieldTheory` is currently registered with the
    /// engine, register one with the default knobs (both fields
    /// disabled).  Called from the `(set-option :finite-field-*)`
    /// branches so subsequent reads through `finite_field_mut` find
    /// the instance to update.
    fn ensure_finite_field_registered(&mut self) {
        if self.solver.finite_field_mut().is_some() {
            return;
        }
        let theory = adsmt_theory_finite_field::FiniteFieldTheory::new(
            adsmt_theory_finite_field::FiniteFieldConfig::default(),
        );
        self.solver.register_theory(Box::new(theory));
    }

    fn record_result(&mut self, r: SatResult) -> LastStatus {
        self.check_sat_seq += 1;
        let status = match &r {
            SatResult::Sat { .. } => LastStatus::Sat,
            SatResult::Unsat { certificate, .. } => {
                let certificate = certificate.clone().map(|mut c| {
                    self.attach_signature(&mut c);
                    c
                });
                self.last_cert = certificate.clone();
                if let Some(cert) = &certificate {
                    self.write_emit_cert(cert);
                }
                LastStatus::Unsat
            }
            SatResult::Unknown { .. } => LastStatus::Unknown,
            SatResult::Abductive { .. } => LastStatus::Abductive,
        };
        self.last_result = Some(r);
        status
    }

    /// Write the proof certificate per `--emit-cert` / `--emit-cert-dir`
    /// in the configured wire format. No-op when neither is set.
    fn write_emit_cert(&self, cert: &adsmt_cert::Certificate) {
        if self.cfg.emit_cert.is_none() && self.cfg.emit_cert_dir.is_none() {
            return;
        }
        let bytes = adsmt_emit_contract::encode(cert, self.cfg.emit_cert_wire);
        let ext = match self.cfg.emit_cert_wire {
            adsmt_emit_contract::Wire::Cbor => "cbor",
            adsmt_emit_contract::Wire::Json => "json",
        };
        if let Some(path) = &self.cfg.emit_cert {
            if let Err(e) = std::fs::write(path, &bytes) {
                eprintln!("(error \"emit-cert: writing {}: {e}\")", path.display());
            }
        }
        if let Some(dir) = &self.cfg.emit_cert_dir {
            let _ = std::fs::create_dir_all(dir);
            let p = dir.join(format!("{}.cert.{ext}", self.check_sat_seq));
            if let Err(e) = std::fs::write(&p, &bytes) {
                eprintln!("(error \"emit-cert: writing {}: {e}\")", p.display());
            }
        }
    }

    fn resolve_sort(&self, sort: &SExpr) -> Result<Type, String> {
        sort_from_sexpr(sort, &self.registry)
    }

    /// Validate that every `(name sort)` binder in `params` and the
    /// `result` sort resolve to something `sort_from_sexpr` knows.
    /// Used by `define-fun`.
    fn validate_binder_refs(&self, params: &[SExpr], result: &SExpr) -> Result<(), String> {
        for p in params {
            param_sort(p, &self.registry)?;
        }
        sort_from_sexpr(result, &self.registry).map(|_| ())
    }

    /// Validate that every bare sort in a `declare-fun` parameter list
    /// resolves, plus the result sort.
    fn validate_sort_only_refs(&self, params: &[SExpr], result: &SExpr) -> Result<(), String> {
        for p in params {
            sort_from_sexpr(p, &self.registry)?;
        }
        sort_from_sexpr(result, &self.registry).map(|_| ())
    }

    /// Build the curried `Type::fun(p1, fun(p2, fun(..., result)))`
    /// type from a `define-fun` signature whose `params` are
    /// `(name sort)` binders. Nullary inputs degenerate to the result
    /// type directly.
    fn define_fn_type(&self, params: &[SExpr], result: &SExpr) -> Result<Type, String> {
        let result_ty = sort_from_sexpr(result, &self.registry)?;
        let mut acc = result_ty;
        for p in params.iter().rev() {
            let p_ty = param_sort(p, &self.registry)?;
            acc = Type::fun(p_ty, acc)
                .map_err(|e| format!("function-type construction failed: {e:?}"))?;
        }
        Ok(acc)
    }

    /// Build the curried function type from a `declare-fun` signature
    /// whose `params` are *bare sorts* (`(declare-fun NAME (S1 S2)
    /// R)`). Nullary inputs degenerate to the result type directly.
    fn declare_fn_type(&self, params: &[SExpr], result: &SExpr) -> Result<Type, String> {
        let result_ty = sort_from_sexpr(result, &self.registry)?;
        let mut acc = result_ty;
        for p in params.iter().rev() {
            let p_ty = sort_from_sexpr(p, &self.registry)?;
            acc = Type::fun(p_ty, acc)
                .map_err(|e| format!("function-type construction failed: {e:?}"))?;
        }
        Ok(acc)
    }

    /// rc.30 (Y4) — register a (possibly parametric, possibly mutually
    /// recursive) bundle of datatypes: their sorts, every
    /// constructor (`C : f₁ × … × fₙ → DT`), and every selector
    /// (`sel : DT → fᵢ`), then hand a `DatatypeDecl` (with arities +
    /// selector names + type params) to the engine's datatype theory.
    ///
    /// Sorts are registered in a first pass so constructor field
    /// sorts can reference the datatype itself (`(seq_cons (tail
    /// (Seq T)))`) and any sibling in the same bundle.
    fn register_datatypes(
        &mut self,
        sorts: Vec<(String, u32)>,
        groups: Vec<adsmt_parser_smtlib2::smtlib::DatatypeGroup>,
    ) -> Result<(), String> {
        use adsmt_core::Kind;
        use adsmt_theory::datatypes::DatatypeDecl;
        if sorts.len() != groups.len() {
            return Err("datatype sort/group count mismatch".into());
        }
        // Pass 1 — register every sort constructor first.
        for (name, arity) in &sorts {
            let kind = if *arity == 0 {
                Kind::Type
            } else {
                Kind::first_order(*arity as usize)
            };
            self.symbols
                .declare_sort(name.clone(), Type::const_(name, kind));
            self.registry.sorts.insert(name.clone(), *arity);
        }
        // Pass 2 — constructors, selectors, and the theory decl.
        for ((name, arity), group) in sorts.iter().zip(groups.iter()) {
            let kind = if *arity == 0 {
                Kind::Type
            } else {
                Kind::first_order(*arity as usize)
            };
            // The datatype's own type, applied to its params:
            // `DT` for arity 0, `(App (App DT T1) …)` otherwise.
            let mut dt_ty = Type::const_(name, kind);
            for p in &group.params {
                dt_ty = Type::app(dt_ty, Type::var(p, Kind::Type))
                    .map_err(|e| format!("datatype `{name}` self-type failed: {e:?}"))?;
            }
            let mut ctor_names = Vec::with_capacity(group.constructors.len());
            let mut selectors_per_ctor: Vec<Vec<String>> =
                Vec::with_capacity(group.constructors.len());
            let mut field_sorts_per_ctor: Vec<Vec<String>> =
                Vec::with_capacity(group.constructors.len());
            for ctor in &group.constructors {
                let mut field_tys = Vec::with_capacity(ctor.selectors.len());
                let mut sel_names = Vec::with_capacity(ctor.selectors.len());
                let mut field_sort_names = Vec::with_capacity(ctor.selectors.len());
                for (sel, sort_sexpr) in &ctor.selectors {
                    let fty = resolve_sort_ctx(sort_sexpr, &self.registry, &group.params)?;
                    // selector : DT → field
                    let sel_ty = Type::fun(dt_ty.clone(), fty.clone())
                        .map_err(|e| format!("selector `{sel}` type failed: {e:?}"))?;
                    self.symbols.declare(sel.clone(), sel_ty);
                    // The field sort NAME (so the Peano `IntegerLike` bridge
                    // can tell a recursive `succ(pred Nat)` from `wrap(Int)`).
                    field_sort_names.push(fty.to_string());
                    field_tys.push(fty);
                    sel_names.push(sel.clone());
                }
                // constructor : field₁ → … → fieldₙ → DT
                let mut ctor_ty = dt_ty.clone();
                for fty in field_tys.iter().rev() {
                    ctor_ty = Type::fun(fty.clone(), ctor_ty)
                        .map_err(|e| format!("constructor `{}` type failed: {e:?}", ctor.name))?;
                }
                self.symbols
                    .declare_constructor(ctor.name.clone(), ctor_ty);
                // Record the selector names so the parser can desugar the
                // recognizer `(is-C t)` / `((_ is C) t)` into the shape
                // biconditional `t = C(sel₀ t, …)` (sound + complete;
                // an uninterpreted tester would over-approximate to `sat`).
                self.symbols
                    .declare_constructor_selectors(ctor.name.clone(), sel_names.clone());
                // rc.30 (Y4) — the constructor's tester `is-C : DT → Bool`
                // (Verus's SMT naming convention).
                let tester_ty = Type::fun(dt_ty.clone(), Type::bool_())
                    .map_err(|e| format!("tester `is-{}` type failed: {e:?}", ctor.name))?;
                self.symbols
                    .declare(format!("is-{}", ctor.name), tester_ty);
                ctor_names.push(ctor.name.clone());
                selectors_per_ctor.push(sel_names);
                field_sorts_per_ctor.push(field_sort_names);
            }
            // Finite enum iff monomorphic with all-nullary constructors.
            let all_nullary = group.params.is_empty()
                && group.constructors.iter().all(|c| c.selectors.is_empty());
            let decl = if all_nullary {
                DatatypeDecl::finite_enum(name.clone(), ctor_names)
            } else {
                DatatypeDecl::inductive(name.clone(), ctor_names)
            }
            .with_selectors(selectors_per_ctor)
            .with_field_sorts(field_sorts_per_ctor)
            .with_params(group.params.clone());
            // Record it for the certificate too (constraint (1) rule 1).
            // The engine gets the theory-side decl; the certificate needs
            // the DECLARATION — constructor arities and selector names,
            // neither of which can be recovered from the terms.
            self.registry.datatypes.push(adsmt_cert::canonical::DatatypeDecl {
                sort_name: decl.sort_name.clone(),
                constructors: decl.constructors.clone(),
                arities: decl.arities.clone(),
                selectors: decl.selectors.clone(),
                field_sorts: decl.field_sorts.clone(),
                params: decl.params.clone(),
                is_finite: decl.is_finite,
            });
            self.solver.declare_datatype(decl);
        }
        Ok(())
    }

    fn assert_expr(&mut self, e: &SExpr, pos: Position) -> Result<(), String> {
        let qid = extract_qid(e);
        let goal_neg = has_goal_negation(e);
        let expanded = inline_defines(e, &self.registry);
        if !self.cfg.no_autodeclare {
            autodeclare_bools(&expanded, &mut self.symbols);
        }
        let term: Term =
            convert_expr(&expanded, &self.symbols).map_err(|err: ConvertError| err.to_string())?;
        if term.type_of() != Type::bool_() {
            return Err(format!(
                "asserted expression is not Bool (got {})",
                term.type_of()
            ));
        }
        let loc = adsmt_cert::SourceLoc::new(pos.line, pos.column);
        self.solver.assert_at(term.clone(), loc);
        self.assertions.push(term);
        self.assertion_qids.push(qid);
        self.assertion_goal_neg.push(goal_neg);
        Ok(())
    }

    /// Record a delegated `unsat` verdict (OxiZ, or CAS without an offline proof):
    /// synthesise an opaque delegated-unsat certificate labelled `source`
    /// (`"oxiz"` / `"cas"`).
    fn record_delegated_unsat(&mut self, source: &str) {
        let cert = self.solver.build_delegated_unsat_cert(source);
        self.install_delegated_cert(cert);
    }

    /// Record a CAS-discharged `unsat` with an OFFLINE-re-checkable certificate: the
    /// `TheoryWitness::Cas` carries the serialized [`adsmt_cas::CasProof`] (obligation
    /// + witness), so `serde_json::from_str::<CasProof>(&proof_json)?.recheck()`
    /// re-verifies it later WITHOUT the CAS or the solver (§7 offline replay).
    #[cfg(feature = "cas")]
    fn record_cas_unsat(&mut self, proof: &adsmt_cas::CasProof) {
        let class = adsmt_delegate::cas::class_kebab(adsmt_cas::classify(&proof.obligation));
        let proof_json = serde_json::to_string(proof).unwrap_or_default();
        let witness =
            adsmt_cert::TheoryWitness::Cas { class: class.to_string(), proof_json };
        let cert = self.solver.build_delegated_unsat_cert_with(witness);
        self.install_delegated_cert(cert);
        // ADVISORY provenance (a backend's step-by-step explanation, when present) →
        // STDERR only, so stdout stays the pure verdict stream (the streaming
        // `<<DONE>>` contract). Text only; it rides AFTER the verdict is fixed and can
        // never move it — same discipline as `--lint` / `--audit-json`. This is the
        // single funnel both CAS-discharge callsites pass through.
        if let Some(prov) = &proof.provenance {
            eprintln!("lu-smt: cas-provenance ({class}): {prov}");
        }
    }


    /// Fill in the certificate's declaration context from what the CLI
    /// already knows (constraint (1) rule 1).
    ///
    /// Everything here was recorded at `declare-*` time and then thrown
    /// away at certificate time, which forced every consumer to
    /// reconstruct declarations by scanning free variables — a
    /// reconstruction that cannot recover constructor arities, selector
    /// names, the `declare-fun` vs `define-fun` distinction, or a sort no
    /// term happens to mention.
    ///
    /// Entries are sorted by name so the same input yields the same
    /// certificate: the registries are hash maps, and iteration order
    /// would otherwise leak into the artifact.
    fn attach_signature(&self, cert: &mut adsmt_cert::Certificate) {
        use adsmt_cert::canonical::{FunDecl, Signature, SortDecl};
        let mut sig = Signature::default();

        let mut sorts: Vec<(&String, &u32)> = self.registry.sorts.iter().collect();
        sorts.sort_by(|a, b| a.0.cmp(b.0));
        for (name, arity) in sorts {
            let builtin = matches!(name.as_str(), "Bool" | "Int" | "Real");
            sig.sorts.push(SortDecl { name: name.clone(), arity: *arity, builtin });
        }

        let mut funs: Vec<(&String, &FunSig)> = self.registry.funs.iter().collect();
        funs.sort_by(|a, b| a.0.cmp(b.0));
        for (name, f) in funs {
            // `declare-fun` params are bare sorts; `define-fun` params are
            // `(name sort)` pairs. Split them so a consumer always reads
            // `params` as sorts, whichever command produced the entry.
            let (mut params, mut param_names) = (Vec::new(), Vec::new());
            for p in &f.params {
                match p {
                    SExpr::List(items) if items.len() == 2 => {
                        param_names.push(items[0].to_string());
                        params.push(items[1].to_string());
                    }
                    other => params.push(other.to_string()),
                }
            }
            sig.funs.push(FunDecl {
                name: name.clone(),
                params,
                param_names,
                result: f.result.to_string(),
                body: f.body.as_ref().map(|b| b.to_string()),
            });
        }

        sig.datatypes = self.registry.datatypes.clone();
        cert.signature = sig;
    }

    /// Emit (under `--emit-cert*`) and cache a delegated-unsat certificate so an
    /// interleaved `(get-proof)` / `(get-model)` stays consistent with the printed
    /// `unsat` line.
    fn install_delegated_cert(&mut self, cert: Option<adsmt_cert::Certificate>) {
        let cert = cert.map(|mut c| {
            self.attach_signature(&mut c);
            c
        });
        if let Some(c) = &cert {
            self.write_emit_cert(c);
        }
        self.last_cert = cert.clone();
        self.last_result = Some(SatResult::Unsat {
            certificate: cert,
            core: adsmt_engine::result::UnsatCore::new(),
        });
        // #402 — this is the single funnel every NON-native unsat (OxiZ
        // delegation, CAS) passes through: mark it so the `--jit-trace-emit`
        // site knows the §3.5.F recorder holds no terminal conflict for this
        // verdict and falls back to the slim (exact-match) trace shape.
        self.nonnative_unsat_last = true;
    }

    /// **CAS delegation** — on a residual `Unknown` (native + OxiZ both undecided),
    /// classify the current sequent into an algebraic obligation and route it to the
    /// manifest-enabled CAS backends. Returns `Some(proof)` iff a backend witness
    /// RE-CHECKS (`adsmt_cas::admit`) — proving the goal `G` valid, hence the SMT
    /// query `H ∧ ¬G` unsat (the verdict is therefore `Unsat`); the returned
    /// [`adsmt_cas::CasProof`] is the offline-re-checkable obligation+witness the
    /// caller embeds in the cert. `None` otherwise (the sound fallback: the caller
    /// keeps the `Unknown` / `Sat`).
    ///
    /// SCOPE (soundness + this-slice bounds):
    /// * disabled unless an `adsmt.toml` `[cas]` manifest was discovered at startup;
    /// * disabled once a `(pop)` desyncs the flat ledger from the solver's scope
    ///   ([`Driver::ledger_desynced`]) — a popped hypothesis must not discharge a goal;
    /// * requires EXACTLY ONE `:goal-negation` assertion (the verus goal-isolation
    ///   tag); the positive goal `G` is recovered by stripping its outer `¬`, and
    ///   every other ledger assertion is a hypothesis;
    /// * routes only the classes whose operators are UNIVERSALLY reserved — ideal
    ///   membership and ∃-Diophantine (`+`/`*`/`=`/`∃`). Compositeness / primality
    ///   need the `prime`-is-built-in `Env` gate (the classifier's precondition) and
    ///   are deferred to a follow-up.
    #[cfg(feature = "cas")]
    fn cas_delegate(&self) -> Option<adsmt_cas::CasProof> {
        let manifest = self.cas_manifest.as_ref()?;
        if self.ledger_desynced {
            return None; // ledger may hold out-of-scope assertions ⇒ unsound to use
        }
        // Defensive: the goal-neg flags must be in lockstep with the assertions; any
        // desync (a missed maintenance site) ⇒ bail rather than mis-index.
        if self.assertion_goal_neg.len() != self.assertions.len() {
            return None;
        }
        // Exactly one goal-negation assertion (the verus `¬G`); else the sequent
        // cannot be split unambiguously.
        let mut goal_idxs = self
            .assertion_goal_neg
            .iter()
            .enumerate()
            .filter_map(|(i, &g)| g.then_some(i));
        let gi = goal_idxs.next()?;
        if goal_idxs.next().is_some() {
            return None; // more than one goal ⇒ ambiguous
        }
        // Recover the POSITIVE goal `G` from the negated-goal assertion `¬G`.
        let goal = self.assertions[gi].dest_not()?;
        let hyps: Vec<Term> = self
            .assertions
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != gi)
            .map(|(_, t)| t.clone())
            .collect();

        // Hand the split typed sequent to the shared CAS delegation core
        // (`adsmt-delegate`): classify (membership / ∃-Diophantine always;
        // compositeness / primality under `arith_builtins_reserved`) → dispatch to
        // the manifest-enabled backends → admit-re-check. `Some(proof)` ⇒ the
        // POSITIVE goal `G` is VALID (so the SMT query `H ∧ ¬G` is UNSAT); the proof
        // is the offline-re-checkable obligation+witness the caller embeds in the
        // cert. This is the SAME core `adsmt-lukb-driver` (adsmtc/adsmtr) now calls.
        adsmt_delegate::cas::try_discharge(&hyps, &goal, manifest)
    }

    /// rc.35.1 follow-up — a **recoverable** per-command error from a
    /// read-only abductive query (`(abduce …)` / `(declare-abducible …)`).
    /// In the persistent-solver **streaming** model (verus runs one
    /// lu-smt per air context and pipes many commands to it) a
    /// `std::process::exit` mid-stream kills the whole session — the
    /// reader thread never sees the `<<DONE>>` sentinel and dies on
    /// `RecvError`. Unlike `(assert)` (where dropping a constraint is
    /// soundness-sensitive), the abductive commands touch neither the
    /// assertion stack nor any verdict, so reporting the error and
    /// skipping the one command is fully sound — that's the cvc5/z3 `-in`
    /// REPL contract. The diagnostic goes to **stderr** so stdout stays
    /// verdicts + sentinels for the streaming reader.
    ///
    /// `--strict-commands` (batch validation, not streaming) keeps the
    /// hard error so a malformed script still fails the run — same policy
    /// the `Raw` arm uses.
    fn recoverable_command_error(&self, cmd: &str, msg: String) -> DispatchResult {
        if self.cfg.strict_commands {
            DispatchResult::Error(13, format!("{cmd}: {msg}"))
        } else {
            eprintln!("lu-smt: {cmd}: {msg} (command skipped, session continues)");
            DispatchResult::Continue
        }
    }

    /// rc.35 — convert an abductive goal / abducible pattern SExpr to a
    /// `Term`, mirroring `(assert …)`'s pipeline (inline `define-fun`s,
    /// auto-declare bare Bools, `convert_expr`). Unlike an assertion it
    /// is NOT routed into the solver — the caller registers it as an
    /// abducible or hands it to `Solver::abduce`.
    fn abductive_term(&mut self, e: &SExpr) -> Result<Term, String> {
        let expanded = inline_defines(e, &self.registry);
        if !self.cfg.no_autodeclare {
            autodeclare_bools(&expanded, &mut self.symbols);
        }
        convert_expr(&expanded, &self.symbols).map_err(|err: ConvertError| err.to_string())
    }

    /// rc.35 — `(declare-abducible <pattern> [<explanation>] [:weight w])`:
    /// register `<pattern>` as a hypothesis the abductive engine may
    /// propose. P3 (weighted abduction) — `weight` is the parsed
    /// `:weight` argument (`None` ⇒ default cost `1.0`, preserved via
    /// `Abducible::new`'s own default rather than this function
    /// special-casing it). A declared, non-default weight is validated
    /// HERE (finite, strictly positive) rather than at parse time — see
    /// `adsmt_parser_smtlib2::smtlib::parse_weight_numeral`'s doc: the
    /// parser stays a pure syntax layer, this is the business-rule
    /// boundary (mirrors how a malformed sort/arity is rejected at the
    /// declaration site, not the tokenizer).
    fn declare_abducible(
        &mut self,
        pattern: &SExpr,
        explanation: Option<&str>,
        weight: Option<f64>,
    ) -> Result<(), String> {
        let term = self.abductive_term(pattern)?;
        let mut a = adsmt_abduce::Abducible::new(term, "declared");
        if let Some(e) = explanation {
            a = a.with_explanation(e);
        }
        if let Some(w) = weight {
            if !w.is_finite() || w <= 0.0 {
                // No "declare-abducible:" prefix here — `recoverable_command_error`
                // (this fn's only caller) already prepends the command name.
                return Err(format!("`:weight` must be a positive finite number, got {w}"));
            }
            a = a.with_weight(w);
        }
        // Keep a CLI-side copy for the `:abduct-theory` subset search
        // (the SLD path reads it back out of the solver instead).
        self.declared_abducibles.push(a.clone());
        self.solver.register_abducible(a);
        Ok(())
    }

    /// rc.35 — run the abductive engine on `goal` and emit the result.
    ///
    /// - `name == None` (`(abduce <goal>)`, adsmt-native): the full
    ///   ranked candidate set as the single-line `abductive` JSON — the
    ///   same shape the `(check-sat)` abductive verdict emits, so the
    ///   Verus / Lean reporters parse it with the existing path.
    /// - `name == Some(n)` (`(get-abduct <n> <goal>)`, cvc5 extension):
    ///   the top-ranked abduct as `(define-fun <n> () Bool <body>)`, and
    ///   arm the `(get-abduct-next)` cursor over the remaining ranked
    ///   candidates.
    fn run_abduce(
        &mut self,
        name: Option<&str>,
        goal: &SExpr,
        history: &str,
    ) -> Result<(), String> {
        // The search strategy is a single total `match` on the derived
        // `AbductMode`. The theory path's candidates are consistent by
        // construction (`TheoryAbduct` can't be built otherwise), so the
        // `:abduct-consistency` annotate/drop pass is only the
        // `SldConsistent` mode's job.
        let mode = self.options.abduct_mode();
        let mut candidates = match mode {
            AbductMode::Theory => self.abduce_theory(goal, history)?,
            AbductMode::Sld | AbductMode::SldConsistent => {
                let term = self.abductive_term(goal)?;
                self.solver.abduce(&term).candidates
            }
        };
        let check = matches!(mode, AbductMode::SldConsistent);
        match name {
            None => {
                // `(abduce …)` — keep every candidate but tag it with a
                // `consistent` field (when the flag is on) so the consumer
                // can rank / dim / filter the vacuous strengthenings.
                let consistency: Option<Vec<bool>> = if check {
                    let mut v = Vec::with_capacity(candidates.len());
                    for rc in &candidates {
                        v.push(self.abduct_is_consistent(&rc.candidate.hypotheses, history));
                    }
                    Some(v)
                } else {
                    None
                };
                println!("abductive");
                println!(
                    "{}",
                    abductive_candidates_json(&candidates, consistency.as_deref())
                );
            }
            Some(n) => {
                // `(get-abduct …)` — the cvc5 `(define-fun …)` form carries
                // no field, so consistency enforcement *drops* the vacuous
                // candidates (true cvc5 semantics: SAT(F ∧ H)).
                if check {
                    candidates
                        .retain(|rc| self.abduct_is_consistent(&rc.candidate.hypotheses, history));
                }
                emit_abduct_define_fun(n, candidates.first());
                self.abduct_cursor = Some(AbductCursor {
                    name: n.to_string(),
                    candidates,
                    next: 1,
                });
            }
        }
        Ok(())
    }

    /// rc.36 — decide `F ∧ (extra)` with the **same completeness the
    /// top-level `(check-sat)` has**: the native engine first (decisive on
    /// the plain arith / EUF fragment, and the only path when OxiZ isn't
    /// configured), then **OxiZ delegation** on an undecided native
    /// verdict — exactly what the main solve does, so an abduce check over
    /// a goal behind an axiomatized / quantified encoding (verus's `Add`,
    /// `Poly`, `fuel`, `:pattern` axioms — where native is `unknown` but
    /// MBQI / e-matching discharges it) is decided, not abandoned.
    ///
    /// `extra` are pushed onto the engine for the native check AND
    /// rendered to SMT-LIB (`term_to_smtlib`) for the delegated query;
    /// `history` is the session buffer, minus the adsmt-specific abductive
    /// commands (which OxiZ can't parse), used as `F`.
    /// #401 — the DELEGATED view of the session buffer: the folded AOT
    /// prelude (when [`Self::aot_prelude_smt`] rendered one) prepended to
    /// `history`, so the delegation backend decides the same constraint set
    /// the native engine restored from the bank. The prefix is CONSTANT for
    /// the whole session, so the streaming persistent context's
    /// monotone-growth invariant (feed only the un-fed suffix) is preserved.
    fn delegation_history<'h>(&self, history: &'h str) -> std::borrow::Cow<'h, str> {
        match &self.aot_prelude_smt {
            Some(p) => std::borrow::Cow::Owned(format!("{p}{history}")),
            None => std::borrow::Cow::Borrowed(history),
        }
    }

    fn decide_fh(&mut self, extra: &[Term], history: &str) -> FhVerdict {
        // 1. Native, in-engine (push/assert/check-sat/pop).
        self.solver.push();
        for t in extra {
            self.solver.assert(t.clone());
        }
        // The abduce search runs THIS native check over the full (often
        // quantified) prelude for up to `MAX_ABDUCT_SUBSETS` subsets, twice each
        // (entailment + consistency). Over a quantified `F` the native engine is
        // INCOMPLETE: its e-matching/instantiation loop can churn for many
        // seconds and still only return `unknown` (the authoritative verdict
        // comes from the OxiZ delegation below). So this per-subset native solve
        // MUST always be bounded — when the session `:rlimit` is unlimited
        // (`:rlimit 0`, which verus sets right before an abduce block) an
        // un-capped per-subset solve churns unboundedly and the whole abduce
        // hangs (verus-fork 2026-06-21 eqvars regression, exposed by the rc.39.2
        // Bool-eq→iff CNF rewrite over the prelude's `Sub` `:pattern` axioms).
        // Cap each native check at a short budget so it bails to `unknown` fast;
        // the session `:rlimit` still applies when it is tighter.
        let native_cap = std::time::Instant::now()
            + std::time::Duration::from_micros(ABDUCE_NATIVE_DEADLINE_US);
        let deadline = Some(
            self.options
                .rlimit_us
                .map(|us| std::time::Instant::now() + std::time::Duration::from_micros(us))
                .map_or(native_cap, |session| session.min(native_cap)),
        );
        let native = self.solver.check_sat_with_deadline(deadline);
        self.solver.pop(1);
        // A native `Sat` is authoritative ONLY on the quantifier-free fragment.
        // On a quantified `F` (the verus prelude's `:pattern` definition axioms,
        // e.g. `(forall ((x …)) (! (= (ens%L x) <ens>) :pattern ((ens%L x))))`)
        // the native engine is an INCOMPLETE quantifier engine: when its
        // e-matcher does not fire a trigger (it misses Bool-sorted *predicate*
        // applications like `(ens%L x)` against an asserted atom `(ens%L c)`), it
        // can return a `sat` whose model VIOLATES the un-instantiated `∀` — so for
        // the abduce entailment/consistency check it is not trustworthy. Defer to
        // OxiZ (the complete authority, which e-matches the pattern) whenever a
        // quantifier is present; trust native's `sat` only if OxiZ cannot decide.
        // `Unsat` is always sound (a refutation is a proof), so it is trusted
        // unconditionally. (verus-fork `abduce-ens-pattern-completeness`.)
        let native_sat = match native {
            SatResult::Unsat { .. } => return FhVerdict::Unsat,
            SatResult::Sat { .. } => {
                // #401 — scan the FOLDED view (an `--aot-load` prelude may
                // carry the quantifiers), and treat an unfoldable prelude as
                // possibly-quantified (conservative: confirm via OxiZ).
                if !history_has_quantifier(&self.delegation_history(history))
                    && !self.aot_delegation_blind
                {
                    return FhVerdict::Sat;
                }
                true // a SUSPECT sat over quantifiers — confirm via OxiZ below
            }
            // `Unknown` / `Abductive` — undecided natively; delegate.
            _ => false,
        };
        if !oxiz_available() {
            // No complete backend to confirm the suspect `sat`: for entailment an
            // unconfirmed verdict is not entailment (caller surfaces only a
            // confirmed abduct); for consistency `Sat`/`Unknown` ≠ `Unsat`, so a
            // real abduct is never falsely dropped.
            return if native_sat { FhVerdict::Sat } else { FhVerdict::Unknown };
        }
        // 2. Delegate the *augmented* query — `F` (adsmt-abductive
        // commands stripped) + `(assert extra)` + `(check-sat)` — through
        // the same OxiZ path the main solve uses. #401: `F` is the FOLDED
        // view, so an `--aot-load` prelude constrains the abduce checks too.
        let mut query = strip_abductive_commands(&self.delegation_history(history));
        for t in extra {
            query.push_str("(assert ");
            query.push_str(&term_to_smtlib(t));
            query.push_str(")\n");
        }
        query.push_str("(check-sat)\n");
        match oxiz_fallback(&query) {
            Some(LastStatus::Unsat) => FhVerdict::Unsat,
            // #401 — a delegated `Sat` blind to an unfoldable AOT prelude
            // decided a SUBSET: fall through to the undecided arm instead.
            Some(LastStatus::Sat) if !self.aot_delegation_blind => FhVerdict::Sat,
            // OxiZ also undecided: keep native's `sat` if it had one (a suspect
            // but un-refuted sat), else `Unknown`.
            _ => {
                if native_sat {
                    FhVerdict::Sat
                } else {
                    FhVerdict::Unknown
                }
            }
        }
    }

    /// rc.35.1 follow-up (rc.36: delegating) — is the abduct `H`
    /// **consistent with the assertion stack** `F`? `SAT(F ∧ H)`. Returns
    /// `false` only when `F ∧ H` is **proven `Unsat`** (native or via
    /// delegation); an `Unknown` is treated as possibly-consistent, so a
    /// real strengthening is never falsely dropped.
    fn abduct_is_consistent(&mut self, hyps: &[Term], history: &str) -> bool {
        !matches!(self.decide_fh(hyps, history), FhVerdict::Unsat)
    }

    /// rc.35.1 follow-up (rc.36: delegating) — does `F ∧ H` **entail** the
    /// goal under the theory? `F ∧ H ⊨ G` iff `F ∧ H ∧ ¬G` is `Unsat`
    /// (the dual of [`Self::abduct_is_consistent`]). `¬G` is the caller's
    /// pre-converted negated goal. An `Unknown` is **not** entailment (we
    /// surface only an abduct the solver — native or OxiZ — confirms).
    fn entails_under_theory(&mut self, hyps: &[Term], neg_goal: &Term, history: &str) -> bool {
        let mut extra: Vec<Term> = hyps.to_vec();
        extra.push(neg_goal.clone());
        matches!(self.decide_fh(&extra, history), FhVerdict::Unsat)
    }

    /// **LINT-VAC** — the advisory **vacuous-context** lint (a pure OBSERVER;
    /// it never changes a verdict). Fires only when the linter is enabled
    /// (`:lint`) and the obligation just DISCHARGED (`unsat`): a discharged
    /// obligation `F ∧ ¬G` is *vacuous* iff the in-scope assumptions `H` (= `F`,
    /// the obligation minus the `:goal-negation`-tagged goal) are *themselves*
    /// unsatisfiable — the goal passed for the wrong reason (a false
    /// precondition / contradictory invariant / `requires false`).
    ///
    /// `SAT(H)` is decided *independently* via the OxiZ delegation — NOT the
    /// live solver, whose stack still holds `¬G` (so a live re-check would just
    /// re-prove the obligation `unsat`, not `H`). A **definite** `unsat` of `H`
    /// raises an `Info`/soft note **attributed to the solver** (intentional
    /// vacuity is common, so never a hard "your spec is broken"); `Sat` /
    /// `Unknown` / no complete backend ⇒ **no claim** (the
    /// soundness-asymmetry-preserving silence). Cost is paid only on the opt-in
    /// `:lint` path, so the un-opted verus hot path is byte-identical.
    fn lint_vacuity(&self, status: &LastStatus, history: &str) {
        if !self.options.lint || !matches!(status, LastStatus::Unsat) || !oxiz_available() {
            return;
        }
        // H = assumptions, minus the negated goal and the abductive/interactive
        // surface; a fresh self-contained query (the same delegation the main
        // solve uses), so the live `F ∧ ¬G` stack is never consulted. #401:
        // the folded view — an AOT prelude is part of `H` (and an `unsat` of a
        // SUBSET of `H` would still soundly imply `H` unsat, so the fold only
        // sharpens detection, never the claim).
        let mut query =
            strip_goal_negation(&strip_abductive_commands(&self.delegation_history(history)));
        query.push_str("(check-sat)\n");
        if let Some(LastStatus::Unsat) = oxiz_fallback(&query) {
            // Build the structured finding (the shared `adsmt-lints` wire) and
            // emit it on the side channel(s) — both go to STDERR so stdout stays
            // the pure verdict stream (the streaming `<<DONE>>` contract intact),
            // and neither can change a verdict.
            let diag = adsmt_lints::LintDiagnostic::new(
                adsmt_lints::LintRule::VacuousContext,
                adsmt_lints::Severity::Info,
                "the solver found these in-scope assumptions unsatisfiable on their own — \
                 this obligation discharges vacuously. If this branch is meant to be \
                 reachable, your assumptions contradict; if it is dead (e.g. `requires \
                 false` / an unreachable arm) this is expected.",
            );
            // (1) human-readable WARNING line.
            eprintln!("lu-smt: lint[vacuous-context]: {}", diag.message);
            // (2) versioned compact JSON document — the IDE / adsmt-lsp / CI
            // channel (a `DiagnosticsDocument`-compatible `{"schema_version":…,
            // "lints":[…]}`), prefixed so a consumer can pick the lines out.
            if let Ok(json) = adsmt_lints::lints_to_json_compact(std::slice::from_ref(&diag)) {
                eprintln!("lu-smt: lint-json: {json}");
            }
        }
    }

    /// rc.35.1 follow-up — **theory-aware abductive search**
    /// (`:abduct-theory`). Finds minimal conjunctions `H` of the declared
    /// abducibles such that `F ∧ H ⊨ G` under the SMT theory **and**
    /// `SAT(F ∧ H)` — the full cvc5 `(get-abduct A φ)` contract — rather
    /// than the default syntactic SLD / α-match (which can't see
    /// `x>0 ∧ y>0 ⊨ x+y>0`).
    ///
    /// Closed-vocabulary, bounded search: BFS over subset size up to
    /// `MAX_ABDUCT_SIZE`, pruning any superset of an already-found
    /// minimal abduct (so only minimal sufficient subsets are returned),
    /// capped at `MAX_ABDUCT_RESULTS` results and `MAX_ABDUCT_SUBSETS`
    /// subsets examined. The empty subset is tried first: if `F` already
    /// entails `G` (and is consistent) the trivial `true` abduct is the
    /// single minimal answer (and prunes every non-empty subset, which
    /// would otherwise *all* spuriously "entail" `G`). Candidates are
    /// ranked by weighted cost (P3: `Σ` each included hypothesis's
    /// declared `:weight`, default `1` — reduces to plain subset-size
    /// minimality when nothing declares a weight); each check honours the
    /// session `:rlimit`/`:timeout`.
    fn abduce_theory(
        &mut self,
        goal: &SExpr,
        history: &str,
    ) -> Result<Vec<RankedCandidate>, String> {
        const MAX_ABDUCT_SIZE: usize = 3;
        const MAX_ABDUCT_RESULTS: usize = 32;
        const MAX_ABDUCT_SUBSETS: usize = 512;

        // `¬G`, converted once through the same pipeline as a goal.
        let neg_goal = self.abductive_term(&SExpr::List(vec![
            SExpr::Symbol("not".to_string()),
            goal.clone(),
        ]))?;
        // Clone the vocabulary out so the per-subset `&mut self` checks
        // don't conflict with iterating `self.declared_abducibles`.
        let mut vocab: Vec<adsmt_abduce::Abducible> = self.declared_abducibles.clone();
        // GOAL-RELEVANCE SEARCH ORDER — examine the most goal-relevant
        // abducibles first so the wall-clock budget reaches a real abduct
        // before it bails (verus-fork 2026-06-21 `eqvars`: the abduct
        // `(= x! y!)` was the 15th of 19 declared abducibles for goal
        // `(= (Sub x! y!) 0)` and the budget bailed at ~28 delegations *just*
        // after reaching it; ranked first it now surfaces in ~3). See
        // [`abduct_goal_relevance`] — this reorders ONLY the search; every
        // candidate still gets the full entailment + consistency check.
        {
            let goal_vars: std::collections::HashSet<String> =
                neg_goal.free_vars().iter().map(|v| v.name.clone()).collect();
            // Precompute one score per abducible (avoid recomputing in the
            // O(n log n) comparison closure), then stable-sort highest first
            // (declaration order breaks ties).
            let mut scored: Vec<(i64, adsmt_abduce::Abducible)> = vocab
                .into_iter()
                .map(|ab| (abduct_goal_relevance(&ab.pattern, &goal_vars), ab))
                .collect();
            scored.sort_by(|a, b| b.0.cmp(&a.0));
            vocab = scored.into_iter().map(|(_, ab)| ab).collect();
        }
        let n = vocab.len();
        // P3 (weighted abduction) — the SAME cost function
        // `rank_candidates_weighted` uses, built once from this search's
        // vocabulary (`declared_abducibles`, not `self.abducibles` — the
        // theory path's own copy, see the field doc). Note this is a
        // SEPARATE concern from `abduct_goal_relevance` above: that
        // reorders which subsets get *examined* before the wall-clock
        // budget bails; this decides which of the *found* abducts is
        // reported best. Deliberately not merged into one heuristic — see
        // this function's doc / the P3 report for why goal-relevance
        // keeps its own separate role.
        let weights: HashMap<Term, f64> =
            vocab.iter().map(|a| (a.pattern.clone(), a.weight)).collect();

        // Each entry pairs the chosen index set (for minimality pruning +
        // the rank score) with a `TheoryAbduct` — a value that *cannot
        // exist* unless its `H` passed both the entailment and consistency
        // checks (the type carries the cvc5 invariant; see `mod abduct`).
        let mut minimal: Vec<(Vec<usize>, abduct::TheoryAbduct)> = Vec::new();
        let mut examined = 0usize;
        // Hard wall-clock backstop for the WHOLE sweep — bounds the cumulative
        // cost of the per-subset solves so the search always terminates with the
        // abducts found so far, never a hang, even under an unlimited session
        // `:rlimit` (verus-fork 2026-06-21 eqvars regression). The session rlimit
        // applies too when it is tighter. Subsets are examined smallest-first, so
        // a budget bail still returns the strongest abducts reached.
        let global_deadline = std::time::Instant::now()
            + std::time::Duration::from_micros(
                self.options
                    .rlimit_us
                    .map_or(ABDUCE_GLOBAL_BUDGET_US, |us| us.min(ABDUCE_GLOBAL_BUDGET_US)),
            );
        let over_budget = || std::time::Instant::now() >= global_deadline;
        for size in 0..=MAX_ABDUCT_SIZE {
            if minimal.len() >= MAX_ABDUCT_RESULTS || examined >= MAX_ABDUCT_SUBSETS || over_budget()
            {
                break;
            }
            if size > n {
                break;
            }
            let mut combo: Vec<usize> = (0..size).collect();
            loop {
                if minimal.len() >= MAX_ABDUCT_RESULTS
                    || examined >= MAX_ABDUCT_SUBSETS
                    || over_budget()
                {
                    break;
                }
                examined += 1;
                // Minimality: skip any superset of an abduct already found.
                if !minimal.iter().any(|(m, _)| is_index_subset(m, &combo)) {
                    let hyps: Vec<Term> =
                        combo.iter().map(|&i| vocab[i].pattern.clone()).collect();
                    let expls = combo.iter().map(|&i| vocab[i].explanation.clone()).collect();
                    let srcs = combo.iter().map(|&i| vocab[i].source.clone()).collect();
                    // The ONLY way to build a `TheoryAbduct` runs both
                    // `F ∧ H ⊨ G` and `SAT(F ∧ H)` — a vacuous (or
                    // non-entailing) abduct can't be constructed, so it
                    // can't reach the output. (Entailment is checked
                    // first inside `verified`, rejecting the common
                    // non-entailing subset in one check-sat.)
                    if let Some(abduct) = abduct::TheoryAbduct::verified(
                        self, hyps, expls, srcs, &neg_goal, history,
                    ) {
                        minimal.push((combo.clone(), abduct));
                    }
                }
                if size == 0 || !next_index_combination(&mut combo, n) {
                    break;
                }
            }
        }

        // Cheapest total weight = strongest (a 1-predicate abduct still
        // outranks a 2-predicate one when every weight defaults to 1 —
        // see `into_ranked`'s doc for why this is a no-op for the
        // unweighted case). `minimal`'s push order is already
        // cardinality-ascending (the outer `for size in 0..=MAX_ABDUCT_SIZE`
        // loop), so this sort is stable and, with all-default weights,
        // reorders nothing — it only takes effect once a declared weight
        // makes a larger, cheaper subset outrank a smaller, pricier one.
        let mut ranked: Vec<RankedCandidate> = minimal
            .into_iter()
            .map(|(_, abduct)| abduct.into_ranked(&weights))
            .collect();
        ranked.sort_by(|a, b| a.score.partial_cmp(&b.score).unwrap());
        Ok(ranked)
    }

    /// rc.35 — `(get-abduct-next)`: emit the next ranked abduct after a
    /// prior `(get-abduct …)`. adsmt already ranks the whole candidate
    /// set, so this just advances the cursor. Without a prior
    /// `(get-abduct …)`, or once the candidates are exhausted, emit
    /// `(fail)` (the cvc5 terminal for "no further abduct").
    fn emit_next_abduct(&mut self) {
        let Some(cur) = self.abduct_cursor.as_mut() else {
            println!("(fail)");
            return;
        };
        let idx = cur.next;
        cur.next += 1;
        let body = cur
            .candidates
            .get(idx)
            .map(|rc| render_abduct_body(&rc.candidate.hypotheses));
        match body {
            Some(b) => println!("(define-fun {} () Bool {b})", cur.name),
            None => println!("(fail)"),
        }
    }

    fn emit_get_model(&self) {
        // SMT-LIB v2.6 model shape: `(<func-decl>*)` where each
        // entry is `(define-fun NAME () SORT VALUE)`. lu-smt
        // surfaces:
        //
        // 1. Defined symbols (`define-fun`) at their declared sort
        //    + the body as the value. Always faithful since the body
        //    is part of the definition.
        // 2. Atoms that appear positively at the top of the
        //    assertion set as `Bool true` (and negated ones as
        //    `Bool false`). This is the conservative truth a `sat`
        //    verdict implies for top-level literals.
        match &self.last_result {
            Some(SatResult::Sat { model }) => {
                println!("(");
                // Defined symbols first.
                for (name, sig) in &self.registry.funs {
                    if let Some(body) = &sig.body {
                        if sig.params.is_empty() {
                            let name = adsmt_names::smtlib_user_symbol(name);
                            println!("  (define-fun {name} () {} {})", sig.result, body);
                        }
                    }
                }
                // Engine-witnessed atom assignments.
                for (name, polarity) in &model.bool_assignments {
                    // the user's spelling (`|5|`, `!x`), not the escaped name
                    let name = adsmt_names::smtlib_user_symbol(name);
                    println!(
                        "  (define-fun {name} () Bool {})",
                        if *polarity { "true" } else { "false" }
                    );
                }
                println!(")");
            }
            // The phrasing ends in the Z3-canonical "model is not
            // available" substring on purpose: a `-V adsmt` driver that
            // reaches `(get-model)` after an incomplete `unknown` then
            // takes air's cheaper not-verified shortcut (smt_verify.rs)
            // instead of parsing an empty model (verus-fork 2026-06-09 §6).
            Some(_) | None => println!(
                "(error \"get-model: the last verdict was not 'sat'; model is not available\")"
            ),
        }
    }

    fn emit_get_unsat_core(&self) {
        match &self.last_result {
            Some(SatResult::Unsat { core, .. }) => {
                // SMT-LIB v2.6: `(<symbol>*)` — the labelled subset of
                // assertions that participate. lu-smt's assertion
                // ledger is unlabelled (no `(! ... :named X)` parse),
                // so the labels are positional (`a0`, `a1`, …) and the
                // engine's UnsatCore tells us which positions
                // participate. An empty `participants` list means the
                // engine couldn't narrow below the full assertion set
                // — we conservatively emit every assertion's label.
                let indices: Vec<usize> = if core.participants.is_empty() {
                    (0..self.assertions.len()).collect()
                } else {
                    core.participants.clone()
                };
                print!("(");
                let mut first = true;
                for i in indices {
                    if !first {
                        print!(" ");
                    }
                    first = false;
                    print!("a{i}");
                }
                println!(")");
            }
            Some(_) | None => println!(
                "(error \"get-unsat-core: the last verdict was not 'unsat'; no core available\")"
            ),
        }
    }

    /// `(get-info :<keyword>)` — SMT-LIB v2.6 § 4.1.7.  The four
    /// standard solver-identity / verdict-introspection keys are
    /// answered per spec; unknown keys produce the spec-shaped
    /// `(error "...")` reply so callers can branch on it.
    ///
    /// `:reason-unknown` is the load-bearing one for subprocess
    /// front-ends — Verus's `SmtProcess` waits for it on every
    /// `(check-sat)` that returned `unknown`, and panics with
    /// "expected :reason-unknown" if the line never arrives.
    fn emit_get_info(&self, keyword: &str) {
        match keyword {
            "name" => println!("(:name \"lu-smt\")"),
            "version" => println!("(:version \"{}\")", env!("CARGO_PKG_VERSION")),
            "authors" => println!("(:authors \"adsmt contributors\")"),
            "reason-unknown" => {
                // SMT-LIB v2.6 § 4.1.7 — `(:reason-unknown
                // <reason>)`.  We translate the engine's internal
                // reason strings into the Z3-style canonical
                // names downstream parsers expect; verus's
                // `air::smt_verify` routes:
                //
                //   - `(:reason-unknown "canceled")`  → Canceled
                //   - `(:reason-unknown "(incomplete …")` (prefix)
                //                                    → Incomplete
                //
                // Anything else is treated as "unexpected output"
                // and aborts the verification, so it's important
                // to land in one of those two buckets when an
                // engine-side rlimit or quantifier limit fires.
                // INVARIANT (Verus interop): the reply MUST be either
                // `"canceled"` or start with `"(incomplete"`.  Verus's
                // `air::smt_verify` maps exactly those two; ANY other
                // string becomes `UnexpectedOutput` and *panics* the
                // driver mid-run.  So every Unknown reason routes into
                // one of the two buckets — cancellation (rlimit /
                // deadline / timeout) vs. incompleteness (the opaque-
                // flatten fallback, SAT-backend give-up, quantifier
                // limits, or anything else).
                let reason = match &self.last_result {
                    Some(SatResult::Unknown { reason }) => {
                        let r = reason.as_str();
                        if r.contains("rlimit")
                            || r.contains("deadline")
                            || r.contains("timeout")
                            || r.contains("canceled")
                        {
                            "canceled".to_string()
                        } else {
                            // Everything else is an incompleteness.
                            // Keep a sanitised one-line detail (no
                            // quotes/parens) after the `(incomplete`
                            // prefix Verus matches on.
                            let detail = r
                                .replace(['"', '(', ')', '\\'], " ")
                                .split_whitespace()
                                .take(8)
                                .collect::<Vec<_>>()
                                .join(" ");
                            format!("(incomplete {detail})")
                        }
                    }
                    _ => "(incomplete unknown)".to_string(),
                };
                println!("(:reason-unknown \"{}\")", reason.replace('"', "\\\""));
            }
            "status" => {
                let status = match &self.last_result {
                    Some(SatResult::Sat { .. }) => "sat",
                    Some(SatResult::Unsat { .. }) => "unsat",
                    Some(SatResult::Unknown { .. }) => "unknown",
                    Some(SatResult::Abductive { .. }) => "abductive",
                    None => "unknown",
                };
                println!("(:status {})", status);
            }
            // SMT-LIB v2.6 § 4.1.7: "If the keyword is not
            // recognized by the solver, an `error` response is
            // expected."  We pick the shape Z3 uses so consumers
            // that branch on it (Verus's
            // `ignore_unexpected_smt` warning path) keep working.
            other => println!(
                "(error \"unsupported info keyword: :{}\")",
                other.replace('"', "\\\"")
            ),
        }
    }
}

/// Resolve a `(<name> <sort>)` parameter binder's sort.
fn param_sort(param: &SExpr, registry: &SymbolRegistry) -> Result<Type, String> {
    if let SExpr::List(items) = param {
        if items.len() == 2 {
            return sort_from_sexpr(&items[1], registry);
        }
    }
    Err(format!("malformed parameter binder: {param}"))
}

/// Resolve an SMT-LIB sort `SExpr` to an `adsmt-core` `Type` against
/// the user's [`SymbolRegistry`]. `Bool` / `Int` / `Real` resolve
/// against the built-in mappings; everything else must have been
/// declared via `declare-sort` / `declare-datatype`.
fn sort_from_sexpr(sort: &SExpr, registry: &SymbolRegistry) -> Result<Type, String> {
    resolve_sort_ctx(sort, registry, &[])
}

/// rc.30 (Y4) — resolve a sort `SExpr` to a [`Type`], handling
/// primitives, declared (possibly parametric, arity > 0) sorts, type
/// **parameters** (`params`, bound to `Type::var`s — used while
/// resolving a parametric datatype's field sorts), and parametric
/// **applications** `(Seq Int)` / `(Map Int Bool)`.
fn resolve_sort_ctx(
    sort: &SExpr,
    registry: &SymbolRegistry,
    params: &[String],
) -> Result<Type, String> {
    use adsmt_core::Kind;
    match sort {
        SExpr::Symbol(s) => {
            if params.iter().any(|p| p == s) {
                return Ok(Type::var(s, Kind::Type));
            }
            match s.as_str() {
                "Bool" => Ok(Type::bool_()),
                "Int" => Ok(Type::const_("Int", Kind::Type)),
                "Real" => Ok(Type::const_("Real", Kind::Type)),
                other => match registry.sorts.get(other).copied() {
                    Some(0) => Ok(Type::const_(other, Kind::Type)),
                    Some(arity) => Err(format!(
                        "sort `{other}` has arity {arity}; used without type arguments"
                    )),
                    None => Err(format!(
                        "unknown sort `{other}` — declare it with `declare-sort` / `declare-datatype` first"
                    )),
                },
            }
        }
        SExpr::List(items) if !items.is_empty() => {
            // `(Head arg1 … argN)` — parametric sort application.
            let head = items[0]
                .as_symbol()
                .ok_or_else(|| "parametric sort head must be a symbol".to_string())?;
            // rc.30 (Y4) — SMT-LIB indexed identifier `(_ BitVec N)`.
            if head == "_" {
                if items.len() == 3
                    && items[1].as_symbol() == Some("BitVec")
                    && let Some(n) = items[2].as_numeric().and_then(|x| x.parse::<u32>().ok())
                {
                    return Ok(adsmt_core::Term::bv_sort(n));
                }
                let idx = items
                    .iter()
                    .skip(1)
                    .filter_map(SExpr::as_symbol)
                    .collect::<Vec<_>>()
                    .join(" ");
                return Err(format!("unsupported indexed sort `(_ {idx} …)`"));
            }
            let arity = registry
                .sorts
                .get(head)
                .copied()
                .ok_or_else(|| format!("unknown parametric sort `{head}`"))?;
            let args = &items[1..];
            if arity as usize != args.len() {
                return Err(format!(
                    "sort `{head}` expects {arity} type argument(s), got {}",
                    args.len()
                ));
            }
            let mut acc = Type::const_(head, Kind::first_order(arity as usize));
            for a in args {
                let at = resolve_sort_ctx(a, registry, params)?;
                acc = Type::app(acc, at)
                    .map_err(|e| format!("sort application `{head}` failed: {e:?}"))?;
            }
            Ok(acc)
        }
        _ => Err(format!("malformed sort: {sort}")),
    }
}

/// Decode a top-level `assert`'s `Term` into the witnessing
/// `(name, polarity)` pair when the assertion is a literal —
/// either a bare Bool variable (positive) or `(not VAR)`
/// (negative).  Returns `None` for compound expressions.
///
/// Currently unused in the CLI body (the
/// abductive-candidate JSON path and `get-model` emitter
/// went through different code paths in the rc.7 → rc.10
/// rewrite).  Kept reachable for the next `get-model`
/// integration cycle; the dead-code lint is silenced
/// accordingly.
#[allow(dead_code)]
fn top_level_bool_polarity(term: &Term) -> Option<(String, bool)> {
    if let TermInner::Var(v) = term.kind()
        && v.ty == Type::bool_()
    {
        return Some((v.name.clone(), true));
    }
    if let TermInner::App(head, arg) = term.kind()
        && let TermInner::Const(c) = head.kind()
        && c.name == "not"
        && let TermInner::Var(v) = arg.kind()
        && v.ty == Type::bool_()
    {
        return Some((v.name.clone(), false));
    }
    None
}

/// Pull a `:qid` attribute out of a `(! body :qid <name> …)` form
/// so the bake path (`--aot-bake`) can preserve it in the `.luart`
/// per-axiom metadata.  Returns `None` for plain `(assert body)`,
/// `(assert (and …))`, or any annotation that doesn't carry a
/// `:qid` attribute.  Verus's prelude tags every emitted axiom
/// with `(! body :qid prelude_<name>)`, so the common bake input
/// will surface the `qid` here uniformly.
fn extract_qid(e: &SExpr) -> Option<String> {
    let xs = e.as_list()?;
    if xs.first().and_then(SExpr::as_symbol) != Some("!") {
        return None;
    }
    // Layout: `! body :attr value :attr value …`.  Step through
    // pairs starting at index 2; the first `:qid` slot's value
    // (next element, a `Symbol` per SMT-LIB v2 `:qid` syntax) is
    // the qid.
    let mut i = 2;
    while i + 1 < xs.len() {
        if let SExpr::Keyword(k) = &xs[i] {
            if k == "qid" {
                if let SExpr::Symbol(name) = &xs[i + 1] {
                    return Some(name.clone());
                }
            }
        }
        i += 2;
    }
    None
}

/// Does the assertion annotation `(! body … :goal-negation …)` carry the
/// `:goal-negation` FLAG (the verus-fork goal-isolation Phase 0)? Unlike `:qid`,
/// it is a bare keyword with no value, so we scan the annotation list for the
/// `goal-negation` [`SExpr::Keyword`]. A plain `(assert body)` (no `!` wrapper) is
/// never a goal. Used by [`Driver::assert_expr`] to tag the negated goal `¬G` so
/// the CAS delegation can split the sequent into `H ⊢ G`.
fn has_goal_negation(e: &SExpr) -> bool {
    let Some(xs) = e.as_list() else { return false };
    if xs.first().and_then(SExpr::as_symbol) != Some("!") {
        return false;
    }
    xs.iter().any(|x| matches!(x, SExpr::Keyword(k) if k == "goal-negation"))
}

// `promote_prime` (SMT-LIB-face `Var("prime")` → built-in `Const("prime")`) and
// `cas_class_kebab` (obligation class → certificate kebab name) moved to the shared
// `adsmt-delegate` crate (`adsmt_delegate::cas::{promote_prime, class_kebab}`) so
// `adsmt-lukb-driver` reuses the SAME CAS delegation logic. See `Driver::cas_delegate`.

/// Expand `define-fun` call sites in `e` against the user's
/// [`SymbolRegistry`] before the term hits `convert_expr`. Nullary
/// defined symbols substitute by their body; arity-N calls replace
/// `(NAME ARG*)` with `body[param_i := ARG_i]` (recursively). Names
/// not in the registry are passed through untouched.
fn inline_defines(e: &SExpr, registry: &SymbolRegistry) -> SExpr {
    match e {
        SExpr::Symbol(name) => {
            if let Some(sig) = registry.funs.get(name) {
                if sig.params.is_empty() {
                    if let Some(body) = &sig.body {
                        return inline_defines(body, registry);
                    }
                }
            }
            e.clone()
        }
        SExpr::List(items) => {
            if let Some(SExpr::Symbol(head)) = items.first() {
                if let Some(sig) = registry.funs.get(head) {
                    if let Some(body) = &sig.body {
                        if items.len() - 1 == sig.params.len() {
                            let mut subst: HashMap<String, SExpr> = HashMap::new();
                            for (param, arg) in sig.params.iter().zip(items.iter().skip(1)) {
                                if let Some(p_name) = param_name(param) {
                                    subst.insert(p_name, inline_defines(arg, registry));
                                }
                            }
                            let substituted = substitute(body, &subst);
                            return inline_defines(&substituted, registry);
                        }
                    }
                }
            }
            SExpr::List(items.iter().map(|i| inline_defines(i, registry)).collect())
        }
        other => other.clone(),
    }
}

fn substitute(template: &SExpr, subst: &HashMap<String, SExpr>) -> SExpr {
    match template {
        SExpr::Symbol(name) => subst.get(name).cloned().unwrap_or_else(|| template.clone()),
        SExpr::List(items) => SExpr::List(items.iter().map(|i| substitute(i, subst)).collect()),
        other => other.clone(),
    }
}

/// Extract the bound-variable name out of a `(<name> <sort>)`
/// parameter binder.
fn param_name(param: &SExpr) -> Option<String> {
    if let SExpr::List(items) = param {
        if let Some(SExpr::Symbol(name)) = items.first() {
            return Some(name.clone());
        }
    }
    None
}

/// Walk `e` and add any bare symbols not yet in `table` as Bool atoms.
/// Convenience over strict SMT-LIB v2 (which requires explicit
/// `declare-const`); opt out via `--no-autodeclare`.
fn autodeclare_bools(e: &SExpr, table: &mut SymbolTable) {
    match e {
        SExpr::Symbol(s) if !is_operator(s) && table.lookup(s).is_none() => {
            table.declare(s, Type::bool_());
        }
        SExpr::List(items) => {
            for sub in items.iter().skip(1) {
                autodeclare_bools(sub, table);
            }
        }
        _ => {}
    }
}

fn is_operator(s: &str) -> bool {
    matches!(
        s,
        "not" | "and" | "or" | "=>" | "=" | "true" | "false" | "ite" | "xor"
    )
}

/// Recognised SMT-LIB logics for the v1.0 engine. Unrecognised
/// logics still parse — a warning surfaces the gap and the engine
/// falls through to `ALL` semantics. See the `set-logic` handler.
fn is_logic_supported(logic: &str) -> bool {
    matches!(
        logic,
        // Quantifier-free fragments the engine handles end-to-end.
        "QF_UF"
            | "QF_LIA"
            | "QF_LRA"
            | "QF_UFLIA"
            | "QF_UFLRA"
            | "QF_BV"
            | "QF_AUFBV"
            | "QF_AUFLIA"
            | "QF_AX"
            | "QF_ABV"
            | "QF_AUFLIRA"
            | "QF_IDL"
            | "QF_RDL"
            // Quantified fragments tier-1..3 + abductive escape.
            | "UF"
            | "LIA"
            | "LRA"
            | "UFLIA"
            | "UFLRA"
            | "AUFLIA"
            | "AUFLIRA"
            | "AUFNIRA"
            | "AUFBV"
            // Universal escape hatch.
            | "ALL"
    )
}

/// CAS-delegation glue tests — exercise the CLI's REAL term producer (`convert_expr`
/// on parsed SMT-LIB) feeding the classifier + dispatcher, so a representation
/// mismatch between the SMT-LIB face and the `adsmt-cas` classifier can't hide.
#[cfg(all(test, feature = "cas"))]
mod cas_glue_tests {
    use super::*;
    use adsmt_core::{Kind, Type};
    use adsmt_parser_smtlib2::sexpr::parse_sexpr;

    fn int_ty() -> Type {
        Type::const_("Int", Kind::Type)
    }

    /// Convert an SMT-LIB assertion body (with x,y,z : Int in scope) to a `Term` via
    /// the CLI's own `convert_expr` — the exact path a real `(assert …)` takes.
    fn convert(body: &str, symbols: &SymbolTable) -> Term {
        let e = parse_sexpr(body).expect("parse");
        convert_expr(&e, symbols).expect("convert")
    }

    fn xyz_symbols() -> SymbolTable {
        let mut s = SymbolTable::new();
        for v in ["x", "y", "z"] {
            s.declare(v.to_string(), int_ty());
        }
        s
    }

    #[test]
    fn has_goal_negation_flags_only_the_tagged_assertion() {
        let goal = parse_sexpr("(! (not (= x z)) :goal-negation)").unwrap();
        let hyp = parse_sexpr("(= (* x y) 1)").unwrap();
        assert!(has_goal_negation(&goal));
        assert!(!has_goal_negation(&hyp));
    }

    #[test]
    fn convert_expr_terms_classify_as_ideal_membership() {
        // The KEY representation check: the SMT-LIB face's `convert_expr` output must
        // be readable by `adsmt_cas::term`. `xy=1 ∧ yz=1 ⊢ x=z` classifies as an
        // ideal-membership obligation (goal `x−z`, generators `xy−1`, `yz−1`).
        let sym = xyz_symbols();
        let h1 = convert("(= (* x y) 1)", &sym);
        let h2 = convert("(= (* y z) 1)", &sym);
        // The goal assertion is `¬(x=z)`; strip the outer `¬` to recover the positive
        // goal `x=z`, exactly as `Driver::cas_delegate` does.
        let neg_goal = convert("(! (not (= x z)) :goal-negation)", &sym);
        let goal = neg_goal.dest_not().expect("¬G is a `not`");
        let ob = adsmt_cas::term::classify_membership(&[h1, h2], &goal);
        assert!(
            ob.is_some(),
            "convert_expr output must classify as ideal membership (representation match)"
        );
    }

    #[test]
    fn membership_discharges_to_unsat_via_singular() {
        // End-to-end through Singular (skip-gated): the re-checked cofactor witness
        // for `xy=1 ∧ yz=1 ⊢ x=z` establishes the goal valid ⇒ Verdict::Unsat.
        let singular_path = std::env::var("ADSMT_SINGULAR_PATH")
            .ok()
            .filter(|p| std::path::Path::new(p).exists())
            .or_else(|| {
                let d = "/usr/bin/Singular";
                std::path::Path::new(d).exists().then(|| d.to_string())
            });
        let Some(path) = singular_path else {
            eprintln!("skipping: Singular not found (set ADSMT_SINGULAR_PATH)");
            return;
        };

        let sym = xyz_symbols();
        let h1 = convert("(= (* x y) 1)", &sym);
        let h2 = convert("(= (* y z) 1)", &sym);
        let goal = convert("(not (= x z))", &sym).dest_not().unwrap();
        let ob = adsmt_cas::term::classify_membership(&[h1, h2], &goal)
            .expect("classifies as membership");

        let manifest = adsmt_cas::manifest::CasManifest::from_adsmt_toml(
            "[cas]\nenabled = [\"singular\"]\n",
        )
        .unwrap();
        let singular = cas_backend_singular::SingularBackend::new(path);
        let backends: Vec<&dyn adsmt_cas::CasBackend> = vec![&singular];
        assert_eq!(
            adsmt_cas::dispatch(&manifest, &backends, &ob),
            adsmt_cas::Disposition::Verdict(adsmt_cas::Verdict::Unsat),
        );
    }

    #[test]
    fn promoted_prime_goal_classifies_as_primality() {
        // A user-`declare-fun`'d `prime` is a `Var`, which the (Const-matching)
        // primality classifier rejects RAW; `promote_prime` (applied under the
        // `arith_builtins_reserved` attestation) turns it into the built-in `Const`
        // so the goal classifies. Exercises the SMT-LIB-face ↔ classifier bridge.
        let mut sym = SymbolTable::new();
        sym.declare("prime".to_string(), Type::fun(int_ty(), Type::bool_()).unwrap());
        let goal = convert("(not (prime 7))", &sym).dest_not().unwrap();
        assert!(
            adsmt_cas::term::classify_primality(&goal).is_none(),
            "a Var-headed `prime` must NOT classify without promotion"
        );
        let promoted = adsmt_delegate::cas::promote_prime(&goal);
        assert!(
            adsmt_cas::term::classify_primality(&promoted).is_some(),
            "the promoted built-in `Const(prime)` classifies as primality"
        );
    }

    #[test]
    fn cas_proof_round_trips_and_re_checks_offline() {
        // F3: the winning CasProof serializes → deserializes → RE-CHECKS via the same
        // `admit`, WITHOUT re-running the CAS — the offline `TheoryWitness::Cas` replay.
        // Skip-gated on Singular (the membership witness producer).
        let path = std::env::var("ADSMT_SINGULAR_PATH")
            .ok()
            .filter(|p| std::path::Path::new(p).exists())
            .or_else(|| {
                let d = "/usr/bin/Singular";
                std::path::Path::new(d).exists().then(|| d.to_string())
            });
        let Some(path) = path else {
            eprintln!("skipping: Singular not found");
            return;
        };
        let sym = xyz_symbols();
        let h1 = convert("(= (* x y) 1)", &sym);
        let h2 = convert("(= (* y z) 1)", &sym);
        let goal = convert("(not (= x z))", &sym).dest_not().unwrap();
        let ob = adsmt_cas::term::classify_membership(&[h1, h2], &goal).unwrap();
        let manifest =
            adsmt_cas::manifest::CasManifest::from_adsmt_toml("[cas]\nenabled = [\"singular\"]\n")
                .unwrap();
        let singular = cas_backend_singular::SingularBackend::new(path);
        let backends: Vec<&dyn adsmt_cas::CasBackend> = vec![&singular];
        let (disp, proof) = adsmt_cas::dispatch_with_proof(&manifest, &backends, &ob);
        assert_eq!(disp, adsmt_cas::Disposition::Verdict(adsmt_cas::Verdict::Unsat));
        let proof = proof.expect("a re-checked proof");
        // Serialize (as embedded in a `TheoryWitness::Cas`) → deserialize → re-check.
        let json = serde_json::to_string(&proof).expect("serialize");
        let back: adsmt_cas::CasProof = serde_json::from_str(&json).expect("deserialize");
        assert_eq!(
            back.recheck(),
            adsmt_cas::Disposition::Verdict(adsmt_cas::Verdict::Unsat),
            "the offline-deserialized proof must re-check to the same verdict"
        );
    }

    #[test]
    fn non_membership_never_over_refutes_a_genuine_sat() {
        // `x=1 ⊬ x=2` (x−2 ∉ ⟨x−1⟩): Singular reports non-membership ⇒ dispatch
        // returns `Unknown`, so the F2 CAS-refutation path returns `None` and can
        // NEVER override a genuine `sat`. Skip-gated on Singular.
        let path = std::env::var("ADSMT_SINGULAR_PATH")
            .ok()
            .filter(|p| std::path::Path::new(p).exists())
            .or_else(|| {
                let d = "/usr/bin/Singular";
                std::path::Path::new(d).exists().then(|| d.to_string())
            });
        let Some(path) = path else {
            eprintln!("skipping: Singular not found");
            return;
        };
        let sym = xyz_symbols();
        let h = convert("(= x 1)", &sym);
        let goal = convert("(not (= x 2))", &sym).dest_not().unwrap();
        let ob = adsmt_cas::term::classify_membership(&[h], &goal)
            .expect("still classifies as a membership obligation");
        let manifest =
            adsmt_cas::manifest::CasManifest::from_adsmt_toml("[cas]\nenabled = [\"singular\"]\n")
                .unwrap();
        let singular = cas_backend_singular::SingularBackend::new(path);
        let backends: Vec<&dyn adsmt_cas::CasBackend> = vec![&singular];
        assert_eq!(
            adsmt_cas::dispatch(&manifest, &backends, &ob),
            adsmt_cas::Disposition::Unknown,
            "a NON-member must NOT re-check to a verdict (no false refutation of sat)",
        );
    }
}

#[cfg(test)]
mod abduct_render_tests {
    use super::*;
    use adsmt_core::Type;

    fn int() -> Type {
        Type::const_("Int", adsmt_core::Kind::Type)
    }

    #[test]
    fn term_to_smtlib_flattens_the_application_spine() {
        // rc.35 — `(> x 0)` is interned as the curried spine `((> x) 0)`;
        // the engine's Display prints `> x 0` (no outer parens), which
        // cvc5 / Verus can't re-read. `term_to_smtlib` must restore
        // `(> x 0)`.
        let inner = Type::fun(int(), Type::bool_()).unwrap();
        let gt = Term::const_(">", Type::fun(int(), inner).unwrap());
        let x = Term::var("x", int());
        let zero = Term::const_("0", int());
        let app = Term::app(Term::app(gt, x).unwrap(), zero).unwrap();
        assert_eq!(term_to_smtlib(&app), "(> x 0)");
    }

    /// #401 — the AOT-prelude fold renders a self-contained prefix: sort +
    /// symbol declarations first (BTree order), then the asserts, with the
    /// HOL `forall (λv. body)` shape restored to the SMT-LIB binder.
    #[test]
    fn prelude_to_smtlib_folds_declarations_asserts_and_quantifiers() {
        let inner = Type::fun(int(), Type::bool_()).unwrap();
        let gt = Term::const_(">", Type::fun(int(), inner).unwrap());
        let x = Term::var("x", int());
        let ten = Term::const_("10", int());
        let a1 = Term::app(Term::app(gt, x).unwrap(), ten).unwrap();
        // ∀v:S. (p v) — an uninterpreted sort + a unary predicate.
        let s = Type::const_("S", adsmt_core::Kind::Type);
        let p_ty = Type::fun(s.clone(), Type::bool_()).unwrap();
        let p = Term::var("p", p_ty);
        let v = adsmt_core::Var { name: "v".to_string(), ty: s };
        let body = Term::app(p, Term::var("v", v.ty.clone())).unwrap();
        let a2 = Term::mk_forall(v, body).unwrap();
        let out = prelude_to_smtlib(&[(a1, None), (a2, None)]).expect("folds");
        assert_eq!(
            out,
            "(declare-sort S 0)\n\
             (declare-fun p (S) Bool)\n\
             (declare-const x Int)\n\
             (assert (> x 10))\n\
             (assert (forall ((v S)) (p v)))\n"
        );
    }

    /// #401 — an unrecognized `Const` head (a datatype constructor: its
    /// `declare-datatypes` is NOT reconstructible from the bank) aborts the
    /// fold; the caller then arms the blind delegated-`Sat` downgrade.
    #[test]
    fn prelude_to_smtlib_abstains_on_a_constructor_const() {
        let c = Type::const_("C", adsmt_core::Kind::Type);
        let inner = Type::fun(c.clone(), Type::bool_()).unwrap();
        let eq = Term::const_("=", Type::fun(c.clone(), inner).unwrap());
        let k = Term::var("k", c.clone());
        let red = Term::const_("red", c); // a ctor, not a numeral/op
        let a = Term::app(Term::app(eq, k).unwrap(), red).unwrap();
        assert!(prelude_to_smtlib(&[(a, None)]).is_none());
    }

    /// #401 — negative integer literals need the `(- 5)` spelling (a bare
    /// `-5` symbol is not an SMT-LIB numeral).
    #[test]
    fn prelude_to_smtlib_respells_negative_literals() {
        let inner = Type::fun(int(), Type::bool_()).unwrap();
        let eq = Term::const_("=", Type::fun(int(), inner).unwrap());
        let x = Term::var("x", int());
        let neg = Term::const_("-5", int());
        let a = Term::app(Term::app(eq, x).unwrap(), neg).unwrap();
        let out = prelude_to_smtlib(&[(a, None)]).expect("folds");
        assert!(out.ends_with("(assert (= x (- 5)))\n"), "got: {out}");
    }

    #[test]
    fn render_abduct_body_handles_zero_one_and_many() {
        let x = Term::var("x", Type::bool_());
        let y = Term::var("y", Type::bool_());
        assert_eq!(render_abduct_body(&[]), "true");
        assert_eq!(render_abduct_body(std::slice::from_ref(&x)), "x");
        assert_eq!(render_abduct_body(&[x, y]), "(and x y)");
    }

    #[test]
    fn abduct_goal_relevance_ranks_goal_equality_highest() {
        // verus-fork `eqvars`: for goal `(= (Sub x! y!) 0)` the abduct
        // `(= x! y!)` must outrank every inequality so the bounded search
        // reaches it first. Score = 2·(shared goal vars) + (top-level `=`).
        use std::collections::HashSet;
        let inner = Type::fun(int(), Type::bool_()).unwrap();
        let eq = Term::const_("=", Type::fun(int(), inner.clone()).unwrap());
        let ge = Term::const_(">=", Type::fun(int(), inner).unwrap());
        let x = Term::var("x!", int());
        let y = Term::var("y!", int());
        let zero = Term::const_("0", int());
        let goal_vars: HashSet<String> =
            ["x!".to_string(), "y!".to_string()].into_iter().collect();
        // (= x! y!): both goal vars + top-level equality → 2·2 + 1 = 5
        let eq_xy = Term::app(Term::app(eq, x.clone()).unwrap(), y.clone()).unwrap();
        // (>= x! y!): both goal vars, not an equality → 2·2 + 0 = 4
        let ge_xy = Term::app(Term::app(ge.clone(), x.clone()).unwrap(), y).unwrap();
        // (>= x! 0): one goal var, not an equality → 2·1 + 0 = 2
        let ge_x0 = Term::app(Term::app(ge, x).unwrap(), zero).unwrap();
        assert_eq!(abduct_goal_relevance(&eq_xy, &goal_vars), 5);
        assert_eq!(abduct_goal_relevance(&ge_xy, &goal_vars), 4);
        assert_eq!(abduct_goal_relevance(&ge_x0, &goal_vars), 2);
        assert!(
            abduct_goal_relevance(&eq_xy, &goal_vars)
                > abduct_goal_relevance(&ge_xy, &goal_vars)
        );
    }

    #[test]
    fn abductive_json_carries_reparseable_term_and_hypotheses() {
        // rc.35.1 — the ranked `abductive` JSON must carry a re-parseable
        // `term` per candidate AND re-parseable `hypotheses` (SMT-LIB via
        // `term_to_smtlib`), not the engine's curried-HOL Display. This is
        // what lets the A2a list view and the A2c back-translation share
        // one parser (verus-fork's request).
        use adsmt_abduce::sld::Candidate;
        let inner = Type::fun(int(), Type::bool_()).unwrap();
        let gt = Term::const_(">", Type::fun(int(), inner).unwrap());
        let x = Term::var("x", int());
        let zero = Term::const_("0", int());
        let gt_x_0 = Term::app(Term::app(gt, x).unwrap(), zero).unwrap();

        let ranked = vec![RankedCandidate {
            candidate: Candidate {
                hypotheses: vec![gt_x_0],
                explanations: vec![Some("x must be positive".into())],
                sources: vec!["declared".into()],
            },
            score: 1.003,
        }];
        // No consistency pass → no `consistent` field.
        let json: serde_json::Value =
            serde_json::from_str(&abductive_candidates_json(&ranked, None)).unwrap();
        let cand = &json["abductive_candidates"][0];
        // Re-parseable, NOT the bare `> x 0` Display.
        assert_eq!(cand["term"], "(> x 0)");
        assert_eq!(cand["hypotheses"][0], "(> x 0)");
        assert_eq!(cand["rank"], 1);
        assert_eq!(cand["explanations"][0], "x must be positive");
        assert!(cand.get("consistent").is_none(), "absent unless checked");
    }

    #[test]
    fn abduct_mode_derivation_is_total_and_theory_subsumes_consistency() {
        // rc.35.1 — the search strategy is derived once into a total enum
        // (the (a) typing refinement); "theory subsumes consistency" lives
        // in exactly this one derivation.
        let mut o = Options::default();
        assert!(matches!(o.abduct_mode(), AbductMode::Sld));
        o.abduct_consistency = true;
        assert!(matches!(o.abduct_mode(), AbductMode::SldConsistent));
        o.abduct_theory = true; // theory subsumes the consistency flag
        assert!(matches!(o.abduct_mode(), AbductMode::Theory));
        o.abduct_consistency = false;
        assert!(matches!(o.abduct_mode(), AbductMode::Theory));
    }

    #[test]
    fn abductive_json_carries_consistent_field_when_checked() {
        // rc.35.1 follow-up — when consistency was checked, each candidate
        // carries a `consistent` boolean (the consumer filters/dims the
        // vacuous ones).
        use adsmt_abduce::sld::Candidate;
        let x = Term::var("x", Type::bool_());
        let ranked = vec![RankedCandidate {
            candidate: Candidate {
                hypotheses: vec![x],
                explanations: vec![None],
                sources: vec!["declared".into()],
            },
            score: 1.0,
        }];
        let json: serde_json::Value =
            serde_json::from_str(&abductive_candidates_json(&ranked, Some(&[false]))).unwrap();
        assert_eq!(json["abductive_candidates"][0]["consistent"], false);
    }

    #[test]
    fn command_head_reads_the_leading_symbol() {
        // rc.36 — the head symbol drives the abductive-command filter.
        assert_eq!(command_head("(declare-abducible (>= x 0))"), Some("declare-abducible"));
        assert_eq!(command_head("  (check-sat)\n"), Some("check-sat"));
        assert_eq!(command_head("(set-option :abduct-theory true)"), Some("set-option"));
        assert_eq!(command_head("()"), None);
        assert_eq!(command_head("   "), None);
    }

    #[test]
    fn strip_abductive_commands_keeps_f_drops_the_abductive_surface() {
        // rc.36 — the delegated query is the session `F` with only the
        // adsmt-specific abductive commands removed (OxiZ can't parse them
        // and `oxiz_inproc` aborts on the first such error). Standard
        // commands — declarations, the quantified `:pattern` axiom, asserts,
        // `set-logic`, and *non*-abductive options — must survive verbatim.
        let history = "(set-logic ALL)\n\
            (declare-fun Add (Int Int) Int)\n\
            (assert (forall ((a Int) (b Int)) (! (= (Add a b) (+ a b)) :pattern ((Add a b)))))\n\
            (declare-const x Int)\n\
            (assert (> x 0))\n\
            (push)\n\
            (check-sat)\n\
            (get-info :reason-unknown)\n\
            (get-model)\n\
            (pop)\n\
            (declare-abducible (>= x 0))\n\
            (set-option :abduct-theory true)\n\
            (set-option :produce-models true)\n\
            (abduce (> (Add x 1) 0))\n\
            (get-abduct A (> x 0))\n\
            (get-abduct-next)\n";
        let f = strip_abductive_commands(history);
        // F survives.
        assert!(f.contains("(set-logic ALL)"));
        assert!(f.contains("(declare-fun Add (Int Int) Int)"));
        assert!(f.contains(":pattern ((Add a b))"));
        assert!(f.contains("(assert (> x 0))"));
        assert!(f.contains("(set-option :produce-models true)"));
        // The push/pop scope structure survives (it shapes F).
        assert!(f.contains("(push)"));
        assert!(f.contains("(pop)"));
        // The abductive surface is gone.
        assert!(!f.contains("declare-abducible"));
        assert!(!f.contains(":abduct-theory"));
        assert!(!f.contains("(abduce "));
        assert!(!f.contains("get-abduct"));
        // The session's INTERACTIVE query/output commands are gone — `decide_fh`
        // appends its OWN terminal `(check-sat)`, and replaying a prior in-scope
        // `(check-sat)` is the streaming consistency/entailment-gate leak trigger
        // (verus-fork non-entailing-candidates repro). Dropping them makes the
        // delegated F-query feed-independent (streaming ≡ batch).
        assert!(!f.contains("(check-sat)"), "prior (check-sat) must be stripped from the delegated F");
        assert!(!f.contains("(get-model)"));
        assert!(!f.contains("get-info"));
    }

    #[test]
    fn strip_goal_negation_drops_only_the_tagged_goal() {
        // The vacuity lint isolates H by dropping the `:goal-negation`-tagged
        // goal assertion (the verus-fork Phase 0 tag) and keeping every other
        // assert. An ordinary `(assert …)` hypothesis must survive verbatim.
        let history = "(declare-const x Int)\n\
            (assert (> x 0))\n\
            (assert (! (not (=> %%loc%%0 (> x 5))) :goal-negation))\n";
        let h = strip_goal_negation(history);
        assert!(h.contains("(declare-const x Int)"));
        assert!(h.contains("(assert (> x 0))"), "the hypothesis survives");
        assert!(!h.contains(":goal-negation"), "the tagged goal is dropped");
        assert!(!h.contains("(> x 5)"), "the goal body goes with it");
        // No tag present ⇒ nothing dropped (idempotent on a tag-free history).
        let plain = "(assert (> x 0))\n(assert (< x 9))\n";
        assert_eq!(strip_goal_negation(plain), plain);
    }
}
