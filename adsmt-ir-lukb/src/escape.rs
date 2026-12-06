//! Escape every user identifier of a parsed module into the kernel name space
//! (`adsmt_names::escape`), right before elaboration.
//!
//! A backtick identifier takes any text, so a user can spell a name the
//! toolchain generates (`!match.0`, `!x.3`, `!sel0.C`, a Skolem `!sk.x.0`) or a
//! numeral (`` `5` ``). Both used to BE the generated object / the number
//! downstream, because kernel and target terms are identified by name. The
//! escape maps a user name that starts with `!` or is numeral-shaped to
//! `!!` + name and leaves every other name alone — injective, and disjoint from
//! the generated namespace (`!…`, never `!!…`) and from the literals.
//!
//! The pass runs on a CLONE of the AST inside `elaborate`, not in the lexer or
//! parser: the printer/parser round trip (and the PEG-vs-oracle corpus
//! differential) sees the user's spelling unchanged. Diagnostics unescape
//! (see [`crate::FaceError`]'s display), so a user reads their own spelling.
//!
//! Left untouched: literals (`IntLit`/`RealLit`, never identifiers), qualified
//! names (refused by the elaborator anyway, so the message keeps the spelling),
//! and the grammar-only items (`theorem`, `import`, `relation`, `instance`),
//! which the elaborator refuses before looking at a name.

use adsmt_names::escape_owned as esc;

use crate::ast::{Arm, Binder, Item, Module, PatArg, Pattern, Term, Type};

pub(crate) fn escape_module(m: &Module) -> Module {
    let mut m = m.clone();
    for it in &mut m.items {
        item(it);
    }
    m
}

fn name(s: &mut String) {
    if adsmt_names::needs_escape(s) {
        *s = esc(s);
    }
}

fn params(ps: &mut [(Vec<String>, Type)]) {
    for (ns, t) in ps {
        ns.iter_mut().for_each(name);
        ty(t);
    }
}

fn item(it: &mut Item) {
    match it {
        Item::Sort(n) => name(n),
        Item::Const(n, t) => {
            name(n);
            ty(t);
        }
        Item::Fn { name: n, params: ps, ret, body, decreases, mutual, .. } => {
            name(n);
            params(ps);
            ty(ret);
            if let Some(b) = body {
                term(b);
            }
            if let Some(d) = decreases {
                term(d);
            }
            for (mn, mps, mret, mbody, mdec) in mutual {
                name(mn);
                params(mps);
                ty(mret);
                if let Some(b) = mbody {
                    term(b);
                }
                if let Some(d) = mdec {
                    term(d);
                }
            }
        }
        Item::Data { name: n, ctors, mutual } => {
            name(n);
            ctor_list(ctors);
            for (mn, mc) in mutual {
                name(mn);
                ctor_list(mc);
            }
        }
        // labels are not kernel names; only the bodies are.
        Item::Axiom(_, t) | Item::Assume(_, t) | Item::Goal(_, t) => term(t),
        Item::Theorem(..) | Item::Import(_) | Item::Relation(_) | Item::Instance(_) => {}
    }
}

fn ctor_list(cs: &mut [crate::ast::Ctor]) {
    for (cn, fields) in cs {
        name(cn);
        for (f, t) in fields {
            if let Some(f) = f {
                name(f);
            }
            ty(t);
        }
    }
}

fn ty(t: &mut Type) {
    match t {
        Type::Name(n) => name(n),
        Type::QName(_) => {}
        // The value parameters of a ring sort (`GF(7)`, `GFPower(2, 8)`) parse
        // as `Type::Name("7")`: they are numerals, not sort names.
        Type::App(n, _) if matches!(n.as_str(), "GF" | "IntModulo" | "GFPower") => {}
        Type::App(n, args) => {
            name(n);
            args.iter_mut().for_each(ty);
        }
        Type::Refine { var, base, pred } => {
            name(var);
            ty(base);
            term(pred);
        }
        Type::Arrow(a, b) => {
            ty(a);
            ty(b);
        }
    }
}

fn binder(b: &mut Binder) {
    b.names.iter_mut().for_each(name);
    ty(&mut b.ty);
    if let Some((_, rhs)) = &mut b.constraint {
        term(rhs);
    }
    if let Some((lo, hi)) = &mut b.range {
        term(lo);
        term(hi);
    }
    if let Some(r) = &mut b.refinement {
        term(r);
    }
    if let Some((e, c)) = &mut b.image {
        term(e);
        term(c);
    }
}

fn term(t: &mut Term) {
    match t {
        Term::Var(n) => name(n),
        Term::QVar(_) | Term::IntLit(_) | Term::RealLit(_) | Term::Bool(_) => {}
        Term::QCall(_, args) => args.iter_mut().for_each(term),
        Term::Not(a) | Term::Neg(a) => term(a),
        Term::Bin(_, a, b) | Term::SolveBy(a, b) => {
            term(a);
            term(b);
        }
        Term::Call(f, args) => {
            name(f);
            args.iter_mut().for_each(term);
        }
        Term::App(f, args) => {
            term(f);
            args.iter_mut().for_each(term);
        }
        Term::Lam { name: n, params: ps, ret, body, .. } => {
            if let Some(n) = n {
                name(n);
            }
            params(ps);
            ty(ret);
            term(body);
        }
        Term::Forall(bs, body, trig) | Term::Exists(bs, body, trig) => {
            bs.iter_mut().for_each(binder);
            term(body);
            for g in trig {
                g.iter_mut().for_each(term);
            }
        }
        Term::If(c, a, b) => {
            term(c);
            term(a);
            term(b);
        }
        Term::Let(n, e, b) => {
            name(n);
            term(e);
            term(b);
        }
        Term::Match(s, arms) => {
            term(s);
            arms.iter_mut().for_each(arm);
        }
    }
}

fn arm(a: &mut Arm) {
    match &mut a.pattern {
        Pattern::Bind(n) => name(n),
        Pattern::Ctor(c, args) => {
            name(c);
            for p in args {
                if let PatArg::Bind(n) = p {
                    name(n);
                }
            }
        }
        Pattern::Wild | Pattern::Bool(_) | Pattern::IntLit(_) | Pattern::RealLit(_) => {}
    }
    if let Some(g) = &mut a.guard {
        term(g);
    }
    term(&mut a.body);
}
