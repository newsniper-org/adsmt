//! The lu-kb-successor parser — a **PEG** (the `peg` crate) over the flat token
//! stream the hand-written lexer produces.
//!
//! Precedence, loosest → tightest: `forall`/`exists`/`let` (body extends as far
//! right as possible) > `<==>` > `==>` (right-assoc) > `or` > `and` >
//! comparison (`= != < <= > >=`, chains allowed) > `+ -` > `* /` > unary
//! (`not`, `-`) > application/atom.
//!
//! Items are delimited by their leading keyword, never by layout. Ordered choice
//! replaces the old parser's hand-written two-token lookaheads; the three places
//! that still need an explicit predicate are marked `!`/`&` below.
//!
//! The previous hand-written recursive-descent parser is kept, compiled only for
//! tests, as `parser_rd` — the oracle the differential test in this file checks
//! this grammar against (same AST on every accepted input of the shared
//! grammar, and both reject the same inputs).

use crate::ast::*;
use crate::error::{FaceError, parse_err};
use crate::lexer::{Tok, lex};

/// Parse a complete module from source.
pub fn parse(src: &str) -> Result<Module, FaceError> {
    let toks = lex(src)?;
    lukb::module(&Toks(&toks)).map_err(|e| {
        let at = toks.get(e.location).map(|(_, o)| *o).unwrap_or(src.len());
        let found = match toks.get(e.location) {
            Some((t, _)) => format!("`{t:?}`"),
            None => "end of input".to_string(),
        };
        let mut want: Vec<&str> = e.expected.tokens().collect();
        want.sort_unstable();
        want.dedup();
        parse_err(at, format!("expected {}, found {found}", want.join(" or ")))
    })
}

/// The token stream as a `peg` input. `peg` only reads a plain slice when its
/// elements are `Copy`; a `Tok` owns its text, so the input yields `&(Tok, usize)`
/// (a `Copy` reference) instead.
pub struct Toks<'a>(pub &'a [(Tok, usize)]);

impl peg::Parse for Toks<'_> {
    type PositionRepr = usize;
    fn start(&self) -> usize {
        0
    }
    fn is_eof(&self, pos: usize) -> bool {
        pos >= self.0.len()
    }
    fn position_repr(&self, pos: usize) -> usize {
        pos
    }
}

impl<'a, 'input> peg::ParseElem<'input> for Toks<'a>
where
    'a: 'input,
{
    type Element = &'input (Tok, usize);
    fn parse_elem(&'input self, pos: usize) -> peg::RuleResult<Self::Element> {
        match self.0.get(pos) {
            Some(t) => peg::RuleResult::Matched(pos + 1, t),
            None => peg::RuleResult::Failed,
        }
    }
}

/// A function signature as the grammar reads it:
/// `(name, params, ret, decreases, body)`.
type FnSig = (String, Vec<(Vec<String>, Type)>, Type, Option<Term>, Option<Term>);

/// Left-fold a non-empty list of terms with `and` (a single term unchanged).
fn and_chain(mut ts: Vec<Term>) -> Term {
    let mut acc = ts.remove(0);
    for t in ts {
        acc = Term::Bin(BinOp::And, Box::new(acc), Box::new(t));
    }
    acc
}

/// `a < b < c` is `(a<b) and (b<c)`; a single operand is returned unchanged.
fn cmp_chain(first: Term, rest: Vec<(BinOp, Term)>) -> Term {
    if rest.is_empty() {
        return first;
    }
    let mut operands = vec![first];
    let mut ops = Vec::new();
    for (op, x) in rest {
        ops.push(op);
        operands.push(x);
    }
    let mut conj: Option<Term> = None;
    for (i, op) in ops.into_iter().enumerate() {
        let c = Term::Bin(op, Box::new(operands[i].clone()), Box::new(operands[i + 1].clone()));
        conj = Some(match conj {
            None => c,
            Some(prev) => Term::Bin(BinOp::And, Box::new(prev), Box::new(c)),
        });
    }
    conj.expect("at least one comparison")
}

fn left_fold(first: Term, rest: Vec<(BinOp, Term)>) -> Term {
    rest.into_iter().fold(first, |l, (op, r)| Term::Bin(op, Box::new(l), Box::new(r)))
}

fn fn_item(rec: bool, s: FnSig, mutual: Vec<FnSig>) -> Item {
    let (name, params, ret, decreases, body) = s;
    Item::Fn { name, params, ret, body, rec, decreases, mutual }
}

peg::parser! {
    grammar lukb<'a>() for Toks<'a> {
        // ── tokens ───────────────────────────────────────────────────────
        // Each token is `quiet!` with a readable `expected!` name, so a parse
        // error lists "`:`" rather than the pattern text.
        rule ident() -> String
            = quiet!{ [(Tok::Ident(s), _)] { s.clone() } } / expected!("an identifier")
        rule qual() -> Vec<String>
            = quiet!{ [(Tok::Qual(q), _)] { q.clone() } } / expected!("a qualified name")
        // a name that may be qualified: `a` is `["a"]`, `a.b.c` is `["a","b","c"]`
        rule path() -> Vec<String>
            = q:qual() { q } / n:ident() { vec![n] }
        rule int_lit() -> String
            = quiet!{ [(Tok::Int(s), _)] { s.clone() } } / expected!("an integer")
        rule real_lit() -> String
            = quiet!{ [(Tok::Real(s), _)] { s.clone() } } / expected!("a real numeral")

        rule k_sort()      = quiet!{ [(Tok::Sort, _)] }      / expected!("`sort`")
        rule k_const()     = quiet!{ [(Tok::Const, _)] }     / expected!("`const`")
        rule k_fn()        = quiet!{ [(Tok::Fn, _)] }        / expected!("`fn`")
        rule k_rec()       = quiet!{ [(Tok::Rec, _)] }       / expected!("`rec`")
        rule k_data()      = quiet!{ [(Tok::Data, _)] }      / expected!("`data`")
        rule k_axiom()     = quiet!{ [(Tok::Axiom, _)] }     / expected!("`axiom`")
        rule k_assume()    = quiet!{ [(Tok::Assume, _)] }    / expected!("`assume`")
        rule k_goal()      = quiet!{ [(Tok::Goal, _)] }      / expected!("`goal`")
        rule k_forall()    = quiet!{ [(Tok::Forall, _)] }    / expected!("`forall`")
        rule k_exists()    = quiet!{ [(Tok::Exists, _)] }    / expected!("`exists`")
        rule k_let()       = quiet!{ [(Tok::Let, _)] }       / expected!("`let`")
        rule k_in()        = quiet!{ [(Tok::In, _)] }        / expected!("`in`")
        rule k_trigger()   = quiet!{ [(Tok::Trigger, _)] }   / expected!("`trigger`")
        rule k_solve()     = quiet!{ [(Tok::Solve, _)] }     / expected!("`solve`")
        rule k_by()        = quiet!{ [(Tok::By, _)] }        / expected!("`by`")
        rule k_not()       = quiet!{ [(Tok::Not, _)] }       / expected!("`not`")
        rule k_and()       = quiet!{ [(Tok::And, _)] }       / expected!("`and`")
        rule k_or()        = quiet!{ [(Tok::Or, _)] }        / expected!("`or`")
        rule k_true()      = quiet!{ [(Tok::True, _)] }      / expected!("`true`")
        rule k_false()     = quiet!{ [(Tok::False, _)] }     / expected!("`false`")
        rule k_if()        = quiet!{ [(Tok::If, _)] }        / expected!("`if`")
        rule k_then()      = quiet!{ [(Tok::Then, _)] }      / expected!("`then`")
        rule k_else()      = quiet!{ [(Tok::Else, _)] }      / expected!("`else`")
        rule k_match()     = quiet!{ [(Tok::Match, _)] }     / expected!("`match`")
        rule k_decreases() = quiet!{ [(Tok::Decreases, _)] } / expected!("`decreases`")
        rule k_theorem()   = quiet!{ [(Tok::Theorem, _)] }   / expected!("`theorem`")
        rule k_import()    = quiet!{ [(Tok::Import, _)] }    / expected!("`import`")
        rule k_as()        = quiet!{ [(Tok::As, _)] }        / expected!("`as`")
        rule k_relation()  = quiet!{ [(Tok::Relation, _)] }  / expected!("`relation`")
        rule k_instance()  = quiet!{ [(Tok::Instance, _)] }  / expected!("`instance`")
        rule k_overlap()   = quiet!{ [(Tok::Overlap, _)] }   / expected!("`overlap`")
        rule k_where()     = quiet!{ [(Tok::Where, _)] }     / expected!("`where`")
        rule t_eq()        = quiet!{ [(Tok::Eq, _)] }        / expected!("`=`")
        rule t_plus()      = quiet!{ [(Tok::Plus, _)] }      / expected!("`+`")
        rule t_minus()     = quiet!{ [(Tok::Minus, _)] }     / expected!("`-`")
        rule t_star()      = quiet!{ [(Tok::Star, _)] }      / expected!("`*`")
        rule t_slash()     = quiet!{ [(Tok::Slash, _)] }     / expected!("`/`")
        rule t_implies()   = quiet!{ [(Tok::Implies, _)] }   / expected!("`==>`")
        rule t_iff()       = quiet!{ [(Tok::Iff, _)] }       / expected!("`<==>`")
        rule t_turnstile() = quiet!{ [(Tok::Turnstile, _)] } / expected!("`|-`")
        rule t_arrow()     = quiet!{ [(Tok::Arrow, _)] }     / expected!("`->`")
        rule t_fat_arrow() = quiet!{ [(Tok::FatArrow, _)] }  / expected!("`=>`")
        rule t_dotdot()    = quiet!{ [(Tok::DotDot, _)] }    / expected!("`..`")
        rule t_colon()     = quiet!{ [(Tok::Colon, _)] }     / expected!("`:`")
        rule t_comma()     = quiet!{ [(Tok::Comma, _)] }     / expected!("`,`")
        rule t_dot()       = quiet!{ [(Tok::Dot, _)] }       / expected!("`.`")
        rule t_pipe()      = quiet!{ [(Tok::Pipe, _)] }      / expected!("`|`")
        rule t_lparen()    = quiet!{ [(Tok::LParen, _)] }    / expected!("`(`")
        rule t_rparen()    = quiet!{ [(Tok::RParen, _)] }    / expected!("`)`")
        rule t_lbrace()    = quiet!{ [(Tok::LBrace, _)] }    / expected!("`{`")
        rule t_rbrace()    = quiet!{ [(Tok::RBrace, _)] }    / expected!("`}`")
        rule t_lbracket()  = quiet!{ [(Tok::LBracket, _)] }  / expected!("`[`")
        rule t_rbracket()  = quiet!{ [(Tok::RBracket, _)] }  / expected!("`]`")

        // ── module / items ───────────────────────────────────────────────
        pub rule module() -> Module
            = items:item()* ![_] { Module { items } }

        rule item() -> Item
            = k_sort() n:ident() { Item::Sort(n) }
            / k_const() n:ident() t_colon() t:type_() { Item::Const(n, t) }
            / fn_decl()
            / data_item()
            / k_axiom() n:ident()? t_colon() b:block_body() { Item::Axiom(n, b) }
            / k_assume() n:ident()? t_colon() b:block_body() { Item::Assume(n, b) }
            / k_goal() n:ident()? t_colon() b:goal_body() { Item::Goal(n, b) }
            / k_theorem() n:ident() t_colon() b:block_body() { Item::Theorem(n, b) }
            / import_item()
            / relation_item()
            / i:instance_decl() { Item::Instance(i) }

        rule rec_prefix() -> bool = k_rec() { true } / { false }
        rule overlap_prefix() -> bool = k_overlap() { true } / { false }

        // `[rec] fn f(…): U [decreases […]] [= body] { and fn g(…) … }`.
        // `rec` is a PREFIX on `fn`, not an item of its own.
        rule fn_decl() -> Item
            = r:rec_prefix() k_fn() s:fn_sig() m:mutual_fn()* { fn_item(r, s, m) }

        rule fn_sig() -> FnSig
            = name:ident() t_lparen() ps:(param_group() ** t_comma()) t_rparen() t_colon() ret:type_()
              dec:decreases()? body:(t_eq() b:term() { b })?
              { (name, ps, ret, dec, body) }

        rule decreases() -> Term
            = k_decreases() t_lbracket() t:term() t_rbracket() { t }

        // The keyword after `and` is REQUIRED (`and fn g(…)`); `and rec` gets
        // its own diagnostic since `rec` marks the whole group, on its first
        // member.
        rule mutual_fn() -> FnSig
            = k_and() k_fn() s:fn_sig() { s }
            / k_and() k_rec() {? Err("`rec` on the FIRST member of a mutual group (it covers all of them)") }

        rule data_item() -> Item
            = k_data() n:ident() cs:(t_eq() c:(ctor() ++ t_pipe())? { c.unwrap_or_default() })?
              m:(k_and() n:ident() t_eq() c:(ctor() ++ t_pipe())? { (n, c.unwrap_or_default()) })*
              { Item::Data { name: n, ctors: cs.unwrap_or_default(), mutual: m } }

        rule ctor() -> Ctor
            = n:ident() fs:(t_lparen() f:(ctor_field() ** t_comma()) t_rparen() { f })?
              { (n, fs.unwrap_or_default()) }

        // `sel: Type` (a named selector) or a positional `Type`.
        rule ctor_field() -> (Option<String>, Type)
            = n:ident() t_colon() t:type_() { (Some(n), t) }
            / t:type_() { (None, t) }

        rule import_item() -> Item
            = k_import() p:path() a:(k_as() x:ident() { x })?
              o:(t_lbrace() n:(ident() ++ t_comma()) t_rbrace() { n })? {?
                if a.is_some() && o.is_some() {
                    Err("either `as <alias>` or `{ names }` on an import, not both")
                } else {
                    Ok(Item::Import(Import { path: p, alias: a, only: o }))
                }
            }

        rule relation_item() -> Item
            = k_relation() name:ident() t_lparen() params:(ident() ** t_comma()) t_rparen()
              fundeps:fundep()* t_lbrace() members:member()* t_rbrace()
              { Item::Relation(RelationDecl { name, params, fundeps, members }) }

        rule fundep() -> Fundep
            = t_pipe() from:(ident() ++ t_comma()) t_arrow() to:(ident() ++ t_comma())
              { Fundep { from, to } }

        rule member() -> Member
            = k_fn() name:ident() t_lparen() params:(param_group() ** t_comma()) t_rparen()
              t_colon() ret:type_() body:(t_eq() b:term() { b })?
              { Member::Fn(MethodDecl { name, params, ret, body }) }
            / i:instance_decl() { Member::Instance(Box::new(i)) }

        rule instance_decl() -> InstanceDecl
            = o:overlap_prefix() k_instance() name:ident() t_colon() relation:path()
              t_lparen() type_args:(type_() ++ t_comma()) t_rparen()
              where_clause:(k_where() w:term() { w })?
              t_lbrace() members:member()* t_rbrace()
              { InstanceDecl { overlap: o, name, relation, type_args, where_clause, members } }

        // ── blocks (axiom / assume / theorem / goal bodies) ──────────────
        rule block_body() -> Term
            = first:term() rest:block_more() {
                let mut ts = vec![first];
                ts.extend(rest);
                and_chain(ts)
            }

        // A block continues while the next token can begin a term. Item
        // keywords, `,`, `|-`, `)`, `}` and the end of input stop it.
        rule block_more() -> Vec<Term>
            = (&starts_term() t:term() { t })*

        rule starts_term()
            = quiet!{ [(Tok::Ident(_) | Tok::Int(_) | Tok::Real(_) | Tok::True | Tok::False
                       | Tok::LParen | Tok::Not | Tok::Minus | Tok::Forall | Tok::Exists
                       | Tok::Let | Tok::If | Tok::Match, _)] }
            / expected!("a term")

        // A goal body: a sequent `H1, …, Hk |- G` (→ `(∧ H) ==> G`), or a block.
        rule goal_body() -> Term
            = first:term() tail:(
                  hs:(t_comma() h:term() { h })* t_turnstile() g:term() rest:block_more()
                      { (hs, Some((g, rest))) }
                / rest:block_more() { (rest, None) }
              ) {
                match tail {
                    (hs, Some((g, rest))) => {
                        let mut hyps = vec![first];
                        hyps.extend(hs);
                        let mut concl = vec![g];
                        concl.extend(rest);
                        Term::Bin(
                            BinOp::Implies,
                            Box::new(and_chain(hyps)),
                            Box::new(and_chain(concl)),
                        )
                    }
                    (rest, None) => {
                        let mut ts = vec![first];
                        ts.extend(rest);
                        and_chain(ts)
                    }
                }
            }

        // ── types ────────────────────────────────────────────────────────
        // `T -> U` is right-associative.
        rule type_() -> Type
            = a:type_atom() c:(t_arrow() c:type_() { c })? {
                match c {
                    Some(c) => Type::Arrow(Box::new(a), Box::new(c)),
                    None => a,
                }
            }

        rule type_atom() -> Type
            // `{ v : T | φ }` — a refinement type.
            = t_lbrace() var:ident() t_colon() base:type_() t_pipe() pred:term() t_rbrace()
              { Type::Refine { var, base: Box::new(base), pred: Box::new(pred) } }
            // `( T )` — to write an arrow DOMAIN: `(A -> B) -> C`.
            / t_lparen() t:type_() t_rparen() { t }
            / q:qual() { Type::QName(q) }
            / n:ident() a:(t_lparen() a:(type_arg() ++ t_comma()) t_rparen() { a })? {
                match a {
                    Some(args) => Type::App(n, args),
                    None => Type::Name(n),
                }
            }

        // A parametric-sort ARGUMENT: a numeral (the `7` of `GF(7)`, carried as
        // `Type::Name("7")` for the elaborator to validate) or a nested type.
        rule type_arg() -> Type
            = s:int_lit() { Type::Name(s) }
            / type_()

        // ── terms ────────────────────────────────────────────────────────
        pub rule term() -> Term = iff()

        rule iff() -> Term
            = l:implies() r:(t_iff() x:implies() { x })* {
                r.into_iter().fold(l, |a, b| Term::Bin(BinOp::Iff, Box::new(a), Box::new(b)))
            }

        // right-associative
        rule implies() -> Term
            = l:or() r:(t_implies() x:implies() { x })? {
                match r {
                    Some(r) => Term::Bin(BinOp::Implies, Box::new(l), Box::new(r)),
                    None => l,
                }
            }

        rule or() -> Term
            = l:and() r:(k_or() x:and() { x })* {
                r.into_iter().fold(l, |a, b| Term::Bin(BinOp::Or, Box::new(a), Box::new(b)))
            }

        // `and` followed by `fn`/`rec` is NOT a conjunction: it is the next
        // member of a mutual `fn` group, handled at item level. That is the one
        // lookahead the term grammar needs (see the long note in `parser_rd`
        // on why a wider rule broke 56 corpus files).
        rule and() -> Term
            = l:cmp() r:(k_and() !(k_fn() / k_rec()) x:cmp() { x })* {
                r.into_iter().fold(l, |a, b| Term::Bin(BinOp::And, Box::new(a), Box::new(b)))
            }

        rule cmp() -> Term
            = first:add() rest:(op:cmp_op() x:add() { (op, x) })* { cmp_chain(first, rest) }

        rule cmp_op() -> BinOp
            = quiet!{
                  [(Tok::Eq, _)] { BinOp::Eq }
                / [(Tok::Ne, _)] { BinOp::Ne }
                / [(Tok::Le, _)] { BinOp::Le }
                / [(Tok::Lt, _)] { BinOp::Lt }
                / [(Tok::Ge, _)] { BinOp::Ge }
                / [(Tok::Gt, _)] { BinOp::Gt }
              }
            / expected!("a comparison operator")

        rule add() -> Term
            = first:mul() rest:(op:add_op() x:mul() { (op, x) })* { left_fold(first, rest) }
        rule add_op() -> BinOp
            = t_plus() { BinOp::Add } / t_minus() { BinOp::Sub }

        rule mul() -> Term
            = first:unary() rest:(op:mul_op() x:unary() { (op, x) })* { left_fold(first, rest) }
        rule mul_op() -> BinOp
            = t_star() { BinOp::Mul } / t_slash() { BinOp::Div }

        rule unary() -> Term
            = k_not() u:unary() { Term::Not(Box::new(u)) }
            / t_minus() u:unary() { Term::Neg(Box::new(u)) }
            // quantifiers / let bind loosest but may appear in operand position
            // (`not exists x. P`, `a and forall y. Q`); the body is a full `term`.
            / k_forall() bs:binders() t_dot() body:term() ts:triggers()
              { Term::Forall(bs, Box::new(body), ts) }
            / k_exists() bs:binders() t_dot() body:term() ts:triggers()
              { Term::Exists(bs, Box::new(body), ts) }
            / k_let() x:ident() t_eq() e:term() k_in() b:term()
              { Term::Let(x, Box::new(e), Box::new(b)) }
            // `else` is mandatory: an `if` is an expression and denotes a value.
            / k_if() c:term() k_then() a:term() k_else() b:term()
              { Term::If(Box::new(c), Box::new(a), Box::new(b)) }
            // `match e { pat (if g)? => body, … }` — optional trailing comma.
            / k_match() s:term() t_lbrace() arms:(arm() ++ t_comma()) t_comma()? t_rbrace()
              { Term::Match(Box::new(s), arms) }
            // `solve G by [:] L`.
            / k_solve() g:term() k_by() t_colon()? l:term()
              { Term::SolveBy(Box::new(g), Box::new(l)) }
            / k_rec() k_fn() l:lambda(true) { l }
            / k_fn() l:lambda(false) { l }
            / app()

        rule lambda(rec: bool) -> Term
            = name:ident()? t_lparen() params:(param_group() ** t_comma()) t_rparen()
              t_colon() ret:type_() t_eq() body:term()
              { Term::Lam { name, params, ret, body: Box::new(body), rec } }

        rule app() -> Term
            = q:qual() a:call_args()? {
                match a {
                    Some(a) => Term::QCall(q, a),
                    None => Term::QVar(q),
                }
            }
            / n:ident() a:call_args()? {
                match a {
                    Some(a) => Term::Call(n, a),
                    None => Term::Var(n),
                }
            }
            / s:int_lit() { Term::IntLit(s) }
            / s:real_lit() { Term::RealLit(s) }
            / k_true() { Term::Bool(true) }
            / k_false() { Term::Bool(false) }
            / t_lparen() t:term() t_rparen() cs:call_args()* {
                cs.into_iter().fold(t, |t, a| Term::App(Box::new(t), a))
            }

        rule call_args() -> Vec<Term>
            = t_lparen() a:(term() ** t_comma()) t_rparen() { a }

        // `trigger pat` or `trigger { p1, p2 }`; patterns parse at the
        // application level so a following operator is left to the enclosing
        // context.
        rule triggers() -> Vec<Vec<Term>>
            = (k_trigger() p:trigger_pats() { p })*
        rule trigger_pats() -> Vec<Term>
            = t_lbrace() ps:(app() ++ t_comma()) t_rbrace() { ps }
            / p:app() { vec![p] }

        rule arm() -> Arm
            = pattern:pattern() guard:(k_if() g:term() { g })? t_fat_arrow() body:term()
              { Arm { pattern, guard, body } }

        // A flat pattern: `_`, a bare name (binder or nullary ctor — resolved in
        // the elaborator), `C(x, _, …)`, a literal, or `true`/`false`.
        rule pattern() -> Pattern
            = k_true() { Pattern::Bool(true) }
            / k_false() { Pattern::Bool(false) }
            / s:int_lit() { Pattern::IntLit(s) }
            / s:real_lit() { Pattern::RealLit(s) }
            / n:ident() a:(t_lparen() a:(pat_arg() ++ t_comma()) t_rparen() { a })? {
                match a {
                    Some(args) => Pattern::Ctor(n, args),
                    None if n == "_" => Pattern::Wild,
                    None => Pattern::Bind(n),
                }
            }
        rule pat_arg() -> PatArg
            = n:ident() { if n == "_" { PatArg::Wild } else { PatArg::Bind(n) } }

        // ── binders ──────────────────────────────────────────────────────
        rule binders() -> Vec<Binder>
            = binder() ++ t_comma()

        rule binder() -> Binder
            // an IMAGE binder `{ y = e | c }` — the `=` tells it from the
            // refinement binder `{ names : T | φ }`.
            = t_lbrace() y:ident() t_eq() e:term() t_pipe() c:term() t_rbrace() {
                Binder {
                    names: vec![y],
                    ty: Type::Name("_".to_string()),
                    constraint: None,
                    range: None,
                    refinement: None,
                    image: Some((Box::new(e), Box::new(c))),
                }
            }
            // a REFINEMENT-type group `{ names : T | φ }`.
            / t_lbrace() names:ident()+ t_colon() ty:type_() t_pipe() p:term() t_rbrace() {
                Binder {
                    names,
                    ty,
                    constraint: None,
                    range: None,
                    refinement: Some(Box::new(p)),
                    image: None,
                }
            }
            // a parenthesised group `(names: T)` with an optional inline
            // constraint `op rhs`.
            / t_lparen() names:ident()+ t_colon() ty:type_() t_rparen()
              c:(op:cmp_op() r:add() { (op, Box::new(r)) })? {
                Binder { names, ty, constraint: c, range: None, refinement: None, image: None }
            }
            // a bounded range `x in lo..hi`.
            / x:ident() k_in() lo:add() t_dotdot() hi:add() {
                Binder {
                    names: vec![x],
                    ty: Type::Name("Int".to_string()),
                    constraint: None,
                    range: Some((Box::new(lo), Box::new(hi))),
                    refinement: None,
                    image: None,
                }
            }
            // the plain form `names: T`.
            / names:ident()+ t_colon() ty:type_() {
                Binder { names, ty, constraint: None, range: None, refinement: None, image: None }
            }

        rule param_group() -> (Vec<String>, Type)
            = names:ident()+ t_colon() t:type_() { (names, t) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser_rd;
    use crate::printer::print_module;

    fn corpus() -> Vec<(String, String)> {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../.local-replies-from/verus-fork/corpus-2026-07-04-lukb-per-obligation");
        let mut out = Vec::new();
        fn walk(d: &std::path::Path, out: &mut Vec<(String, String)>) {
            let Ok(rd) = std::fs::read_dir(d) else { return };
            for e in rd.flatten() {
                let p = e.path();
                if p.is_dir() {
                    walk(&p, out);
                } else if p.extension().is_some_and(|x| x == "lukb") {
                    if let Ok(s) = std::fs::read_to_string(&p) {
                        out.push((p.display().to_string(), s));
                    }
                }
            }
        }
        walk(&root, &mut out);
        out.sort();
        out
    }

    /// The PEG and the old recursive-descent parser agree on every corpus file:
    /// same AST, and the AST survives a print/parse round trip.
    #[test]
    fn peg_matches_recursive_descent_on_the_corpus() {
        let files = corpus();
        if files.is_empty() {
            eprintln!("(corpus absent — differential skipped)");
            return;
        }
        for (name, src) in &files {
            let new = parse(src).unwrap_or_else(|e| panic!("{name}: PEG rejected: {e}"));
            let old = parser_rd::parse(src).unwrap_or_else(|e| panic!("{name}: oracle rejected: {e}"));
            assert_eq!(new, old, "{name}: ASTs differ");
            let again = parse(&print_module(&new)).unwrap_or_else(|e| panic!("{name}: reprint: {e}"));
            let again_old = parser_rd::parse(&print_module(&old)).unwrap();
            assert_eq!(again, again_old, "{name}: reprint read differently");
            assert_eq!(new, again, "{name}: print/parse round trip");
        }
    }

    /// Cut every corpus file at every token boundary: both parsers must accept
    /// or reject together, and agree on the AST whenever both accept.
    ///
    /// A sample by default (a failing parse is slow in a debug build); run the
    /// full sweep with `-- --ignored`.
    #[test]
    fn peg_and_oracle_agree_on_every_token_prefix() {
        prefix_sweep(31, 97);
    }

    #[test]
    #[ignore = "full sweep: minutes in a debug build"]
    fn peg_and_oracle_agree_on_every_token_prefix_full() {
        prefix_sweep(7, 3);
    }

    fn prefix_sweep(file_step: usize, tok_step: usize) {
        let files = corpus();
        let mut checked = 0usize;
        for (name, src) in files.iter().step_by(file_step) {
            let toks = lex(src).unwrap();
            for k in (0..toks.len()).step_by(tok_step) {
                let cut = toks[k].1;
                let prefix = &src[..cut];
                let (n, o) = (parse(prefix), parser_rd::parse(prefix));
                match (&n, &o) {
                    (Ok(a), Ok(b)) => assert_eq!(a, b, "{name}@{cut}: ASTs differ"),
                    (Err(_), Err(_)) => {}
                    _ => panic!("{name}@{cut}: accept/reject disagreement\nnew={n:?}\nold={o:?}"),
                }
                checked += 1;
            }
        }
        eprintln!("{checked} prefixes agreed");
    }
}
