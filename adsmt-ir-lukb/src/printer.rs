//! A **round-trip pretty-printer** for the lu-kb-successor surface AST: render
//! a [`Module`]/[`Term`] back to canonical source text. `parse(print(m))`
//! recovers `m` (the printer emits canonical equality `=`, dot-delimited
//! quantifiers, and the obligation items). Operator precedence is restored with
//! the minimum parentheses needed.

use std::fmt::Write;

use crate::ast::*;

/// Render a whole module to canonical source.
pub fn print_module(m: &Module) -> String {
    let mut out = String::new();
    for (i, it) in m.items.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        print_item(&mut out, it);
        out.push('\n');
    }
    out
}

/// Emit an identifier, backtick-quoting it when a bare spelling would not lex
/// back as this exact symbol (special characters, empty, or a keyword
/// collision — see [`crate::lexer::ident_needs_quote`]).
fn id(out: &mut String, s: &str) {
    if crate::lexer::ident_needs_quote(s) {
        out.push('`');
        out.push_str(s);
        out.push('`');
    } else {
        out.push_str(s);
    }
}

/// Emit a space-separated group of binder/parameter names, each quoted as
/// needed.
fn ids(out: &mut String, names: &[String]) {
    for (i, name) in names.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        id(out, name);
    }
}

fn print_item(out: &mut String, it: &Item) {
    match it {
        Item::Sort(s) => {
            out.push_str("sort ");
            id(out, s);
        }
        Item::Const(x, ty) => {
            out.push_str("const ");
            id(out, x);
            out.push_str(": ");
            print_type(out, ty);
        }
        Item::Fn { name, params, ret, body, rec, decreases, mutual } => {
            if *rec {
                out.push_str("rec ");
            }
            out.push_str("fn ");
            id(out, name);
            out.push('(');
            for (i, (names, ty)) in params.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                ids(out, names);
                out.push_str(": ");
                print_type(out, ty);
            }
            out.push_str("): ");
            print_type(out, ret);
            if let Some(dec) = decreases {
                out.push_str(" decreases [");
                print_term(out, dec, 0);
                out.push(']');
            }
            if let Some(b) = body {
                out.push_str(" = ");
                print_term(out, b, 0);
            }
            for (mname, mparams, mret, mdecreases, mbody) in mutual {
                out.push_str(" and fn ");
                id(out, mname);
                out.push('(');
                for (i, (names, ty)) in mparams.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    ids(out, names);
                    out.push_str(": ");
                    print_type(out, ty);
                }
                out.push_str("): ");
                print_type(out, mret);
                if let Some(dec) = mdecreases {
                    out.push_str(" decreases [");
                    print_term(out, dec, 0);
                    out.push(']');
                }
                if let Some(b) = mbody {
                    out.push_str(" = ");
                    print_term(out, b, 0);
                }
            }
        }
        Item::Data { name, ctors, mutual } => {
            out.push_str("data ");
            id(out, name);
            out.push_str(" = ");
            for (i, (cname, fields)) in ctors.iter().enumerate() {
                if i > 0 {
                    out.push_str(" | ");
                }
                id(out, cname);
                if !fields.is_empty() {
                    out.push('(');
                    for (j, (sel, ty)) in fields.iter().enumerate() {
                        if j > 0 {
                            out.push_str(", ");
                        }
                        if let Some(s) = sel {
                            id(out, s);
                            out.push_str(": ");
                        }
                        print_type(out, ty);
                    }
                    out.push(')');
                }
            }
            for (mname, mctors) in mutual {
                out.push_str(" and ");
                id(out, mname);
                out.push_str(" = ");
                for (i, (cname, fields)) in mctors.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" | ");
                    }
                    id(out, cname);
                    if !fields.is_empty() {
                        out.push('(');
                        for (j, (sel, ty)) in fields.iter().enumerate() {
                            if j > 0 {
                                out.push_str(", ");
                            }
                            if let Some(s) = sel {
                                id(out, s);
                                out.push_str(": ");
                            }
                            print_type(out, ty);
                        }
                        out.push(')');
                    }
                }
            }
        }
        Item::Axiom(n, t) => print_keyed(out, "axiom", n, t),
        Item::Assume(n, t) => print_keyed(out, "assume", n, t),
        Item::Goal(n, t) => print_keyed(out, "goal", n, t),
        Item::Theorem(n, t) => {
            out.push_str("theorem ");
            id(out, n);
            out.push_str(": ");
            print_term(out, t, 0);
        }
        Item::Import(i) => {
            out.push_str("import ");
            print_path(out, &i.path);
            if let Some(a) = &i.alias {
                out.push_str(" as ");
                id(out, a);
            }
            if let Some(names) = &i.only {
                out.push_str(" { ");
                for (k, n) in names.iter().enumerate() {
                    if k > 0 {
                        out.push_str(", ");
                    }
                    id(out, n);
                }
                out.push_str(" }");
            }
        }
        Item::Relation(r) => {
            out.push_str("relation ");
            id(out, &r.name);
            out.push('(');
            print_names(out, &r.params);
            out.push(')');
            for fd in &r.fundeps {
                out.push_str(" | ");
                print_names(out, &fd.from);
                out.push_str(" -> ");
                print_names(out, &fd.to);
            }
            print_members(out, &r.members, 1);
        }
        Item::Instance(i) => print_instance(out, i, 0),
    }
}

/// A comma-separated name list, each quoted as needed.
fn print_names(out: &mut String, names: &[String]) {
    for (k, n) in names.iter().enumerate() {
        if k > 0 {
            out.push_str(", ");
        }
        id(out, n);
    }
}

/// A qualified name: segments joined by `.` with no whitespace, each quoted as
/// needed (a segment spelled like a keyword, or with odd characters, is
/// backtick-quoted, which the lexer accepts as a segment).
fn print_path(out: &mut String, segs: &[String]) {
    for (k, seg) in segs.iter().enumerate() {
        if k > 0 {
            out.push('.');
        }
        id(out, seg);
    }
}

fn indent(out: &mut String, depth: usize) {
    for _ in 0..depth {
        out.push_str("    ");
    }
}

fn print_instance(out: &mut String, i: &InstanceDecl, depth: usize) {
    if i.overlap {
        out.push_str("overlap ");
    }
    out.push_str("instance ");
    id(out, &i.name);
    out.push_str(": ");
    print_path(out, &i.relation);
    out.push('(');
    for (k, t) in i.type_args.iter().enumerate() {
        if k > 0 {
            out.push_str(", ");
        }
        print_type(out, t);
    }
    out.push(')');
    if let Some(w) = &i.where_clause {
        out.push_str(" where ");
        print_term(out, w, 0);
    }
    print_members(out, &i.members, depth + 1);
    let _ = depth;
}

/// A `{ … }` member block, one member per line at `depth`.
fn print_members(out: &mut String, ms: &[Member], depth: usize) {
    out.push_str(" {\n");
    for m in ms {
        indent(out, depth);
        match m {
            Member::Fn(f) => {
                out.push_str("fn ");
                id(out, &f.name);
                out.push('(');
                for (k, (names, ty)) in f.params.iter().enumerate() {
                    if k > 0 {
                        out.push_str(", ");
                    }
                    ids(out, names);
                    out.push_str(": ");
                    print_type(out, ty);
                }
                out.push_str("): ");
                print_type(out, &f.ret);
                if let Some(b) = &f.body {
                    out.push_str(" = ");
                    print_term(out, b, 0);
                }
            }
            Member::Instance(i) => print_instance(out, i, depth),
        }
        out.push('\n');
    }
    indent(out, depth.saturating_sub(1));
    out.push('}');
}

fn print_keyed(out: &mut String, kw: &str, name: &Option<String>, t: &Term) {
    out.push_str(kw);
    if let Some(n) = name {
        out.push(' ');
        id(out, n);
    }
    out.push_str(": ");
    print_term(out, t, 0);
}

fn print_type(out: &mut String, ty: &Type) {
    match ty {
        Type::Name(n) => id(out, n),
        Type::QName(q) => print_path(out, q),
        Type::App(n, args) => {
            id(out, n);
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                print_type(out, a);
            }
            out.push(')');
        }
        Type::Refine { var, base, pred } => {
            // `{ v : T | φ }`
            out.push_str("{ ");
            id(out, var);
            out.push_str(": ");
            print_type(out, base);
            out.push_str(" | ");
            print_term(out, pred, 0);
            out.push_str(" }");
        }
        Type::Arrow(dom, cod) => {
            // `T -> U`, right-associative: parenthesise an arrow DOMAIN (the left
            // of `->` binds tighter), leave an arrow codomain bare.
            if matches!(**dom, Type::Arrow(..)) {
                out.push('(');
                print_type(out, dom);
                out.push(')');
            } else {
                print_type(out, dom);
            }
            out.push_str(" -> ");
            print_type(out, cod);
        }
    }
}

// precedence levels (higher binds tighter), matching the parser ladder.
fn prec(op: BinOp) -> u8 {
    match op {
        BinOp::Iff => 1,
        BinOp::Implies => 2,
        BinOp::Or => 3,
        BinOp::And => 4,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 5,
        BinOp::Add | BinOp::Sub => 6,
        BinOp::Mul | BinOp::Div => 7,
    }
}

fn op_str(op: BinOp) -> &'static str {
    match op {
        BinOp::Iff => "<==>",
        BinOp::Implies => "==>",
        BinOp::Or => "or",
        BinOp::And => "and",
        BinOp::Eq => "=",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
    }
}

/// Render `t`, parenthesising when its top operator binds looser than `ctx`
/// (the surrounding precedence).
fn print_term(out: &mut String, t: &Term, ctx: u8) {
    match t {
        Term::Var(s) => id(out, s),
        Term::QVar(q) => print_path(out, q),
        Term::QCall(q, args) => {
            print_path(out, q);
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                print_term(out, a, 0);
            }
            out.push(')');
        }
        Term::IntLit(s) | Term::RealLit(s) => out.push_str(s),
        Term::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Term::Not(a) => {
            // `not` binds like unary (prec 8); parenthesise if context is tighter.
            paren_if(out, ctx > 8, |o| {
                o.push_str("not ");
                print_term(o, a, 8);
            });
        }
        Term::Neg(a) => paren_if(out, ctx > 8, |o| {
            o.push('-');
            print_term(o, a, 8);
        }),
        Term::Bin(op, l, r) => {
            let p = prec(*op);
            paren_if(out, ctx > p, |o| {
                // left-assoc for most; print left at p, right at p+1 to force
                // parens on a same-prec right child (safe over-parenthesisation
                // only for right-nesting of left-assoc ops).
                // `==>` is right-associative, so it is the LEFT child that needs
                // the parentheses; a comparison does not chain with a comparison
                // operand (`(a = b) = c` is not `a = b = c`, which the parser
                // reads as the conjunction `a = b and b = c`), so both children
                // of one are printed above its level.
                let (lp, rp) = match op {
                    BinOp::Implies => (p + 1, p),
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        (p + 1, p + 1)
                    }
                    _ => (p, p + 1),
                };
                print_term(o, l, lp);
                let _ = write!(o, " {} ", op_str(*op));
                print_term(o, r, rp);
            });
        }
        Term::Call(f, args) => {
            id(out, f);
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                print_term(out, a, 0);
            }
            out.push(')');
        }
        Term::Forall(bs, body, trigs) => print_quant(out, "forall", bs, body, trigs, ctx),
        Term::Exists(bs, body, trigs) => print_quant(out, "exists", bs, body, trigs, ctx),
        // like `let … in`, an `if` binds loosest (the else-branch extends
        // maximally right), so parenthesise inside any operator context.
        Term::If(c, a, b) => paren_if(out, ctx > 0, |o| {
            o.push_str("if ");
            print_term(o, c, 0);
            o.push_str(" then ");
            print_term(o, a, 0);
            o.push_str(" else ");
            print_term(o, b, 0);
        }),
        Term::Let(x, e, body) => paren_if(out, ctx > 0, |o| {
            o.push_str("let ");
            id(o, x);
            o.push_str(" = ");
            print_term(o, e, 0);
            o.push_str(" in ");
            print_term(o, body, 0);
        }),
        Term::SolveBy(g, l) => paren_if(out, ctx > 0, |o| {
            o.push_str("solve ");
            print_term(o, g, 0);
            o.push_str(" by ");
            print_term(o, l, 0);
        }),
        Term::Match(scrut, arms) => paren_if(out, ctx > 0, |o| {
            o.push_str("match ");
            print_term(o, scrut, 0);
            o.push_str(" { ");
            for (i, arm) in arms.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                print_pattern(o, &arm.pattern);
                if let Some(g) = &arm.guard {
                    o.push_str(" if ");
                    print_term(o, g, 0);
                }
                o.push_str(" => ");
                print_term(o, &arm.body, 0);
            }
            o.push_str(" }");
        }),
        Term::App(f, args) => {
            // The callee prints bare only when it is itself an application
            // (`f(x)(y)`); anything else — a `fun` literal, a `let`, an
            // operator expression — needs parentheses, because the surface has
            // no other way back to an APPLICATION node. Without them the
            // printer emitted text that re-parses as a different tree (or as a
            // `Call`), so print → parse was not the identity on any term
            // applying a non-application.
            if matches!(**f, Term::App(..)) {
                print_term(out, f, 10);
            } else {
                out.push('(');
                print_term(out, f, 0);
                out.push(')');
            }
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                print_term(out, a, 0);
            }
            out.push(')');
        }
        Term::Lam { name, params, ret, body, rec } => paren_if(out, ctx > 0, |o| {
            if *rec {
                o.push_str("rec ");
            }
            o.push_str("fn ");
            if let Some(n) = name {
                id(o, n);
            }
            o.push('(');
            let mut first = true;
            for (names, ty) in params {
                if !first {
                    o.push_str(", ");
                }
                first = false;
                for (j, n) in names.iter().enumerate() {
                    if j > 0 {
                        o.push(' ');
                    }
                    id(o, n);
                }
                o.push_str(": ");
                print_type(o, ty);
            }
            o.push_str("): ");
            print_type(o, ret);
            o.push_str(" = ");
            print_term(o, body, 0);
        }),
    }
}

fn print_pattern(out: &mut String, p: &Pattern) {
    match p {
        Pattern::Wild => out.push('_'),
        Pattern::Bind(n) => id(out, n),
        Pattern::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Pattern::IntLit(s) | Pattern::RealLit(s) => out.push_str(s),
        Pattern::Ctor(n, args) => {
            id(out, n);
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                match a {
                    PatArg::Wild => out.push('_'),
                    PatArg::Bind(x) => id(out, x),
                }
            }
            out.push(')');
        }
    }
}

fn print_quant(out: &mut String, kw: &str, bs: &[Binder], body: &Term, trigs: &[Vec<Term>], ctx: u8) {
    // quantifiers are the loosest; parenthesise inside any operator context.
    paren_if(out, ctx > 0, |o| {
        o.push_str(kw);
        o.push(' ');
        for (i, b) in bs.iter().enumerate() {
            if i > 0 {
                o.push_str(", ");
            }
            if let Some((lo, hi)) = &b.range {
                // `x in lo..hi`
                ids(o, &b.names);
                o.push_str(" in ");
                print_term(o, lo, 6);
                o.push_str("..");
                print_term(o, hi, 6);
            } else if let Some((op, rhs)) = &b.constraint {
                // `(names: T) op rhs`
                o.push('(');
                ids(o, &b.names);
                o.push_str(": ");
                print_type(o, &b.ty);
                o.push(')');
                let _ = write!(o, " {} ", op_str(*op));
                print_term(o, rhs, 6); // rhs parsed at the `add` level
            } else if let Some(pred) = &b.refinement {
                // `{names : T | φ}` — a refinement-type binder
                o.push_str("{ ");
                ids(o, &b.names);
                o.push_str(": ");
                print_type(o, &b.ty);
                o.push_str(" | ");
                print_term(o, pred, 0);
                o.push_str(" }");
            } else if let Some((e, c)) = &b.image {
                // `{ y = e | c }` — an image binder
                o.push_str("{ ");
                ids(o, &b.names);
                o.push_str(" = ");
                print_term(o, e, 0);
                o.push_str(" | ");
                print_term(o, c, 0);
                o.push_str(" }");
            } else {
                ids(o, &b.names);
                o.push_str(": ");
                print_type(o, &b.ty);
            }
        }
        o.push_str(". ");
        print_term(o, body, 0);
        for pats in trigs {
            o.push_str(" trigger ");
            if pats.len() == 1 {
                print_term(o, &pats[0], 8); // application level
            } else {
                o.push_str("{ ");
                for (i, p) in pats.iter().enumerate() {
                    if i > 0 {
                        o.push_str(", ");
                    }
                    print_term(o, p, 0);
                }
                o.push_str(" }");
            }
        }
    });
}

fn paren_if(out: &mut String, cond: bool, f: impl FnOnce(&mut String)) {
    if cond {
        out.push('(');
        f(out);
        out.push(')');
    } else {
        f(out);
    }
}
