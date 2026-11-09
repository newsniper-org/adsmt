//! The theorem-package / type-relation item grammar: `theorem`,
//! `import`, `relation`, and (nested) `instance`. Grammar only — none of these
//! is elaborated yet, and elaboration must REFUSE rather than skip them.

use adsmt_ir_lukb::ast::*;
use adsmt_ir_lukb::{FaceError, elaborate, parse, print_module};

fn rt(src: &str) -> Module {
    let m = parse(src).unwrap_or_else(|e| panic!("parse {src:?}: {e}"));
    let printed = print_module(&m);
    let again = parse(&printed).unwrap_or_else(|e| panic!("reparse {printed:?}: {e}"));
    assert_eq!(m, again, "round trip through:\n{printed}");
    m
}

#[test]
fn theorem_has_a_required_name() {
    let m = rt("theorem t1: forall x: Int. x + 0 = x");
    assert!(matches!(&m.items[0], Item::Theorem(n, _) if n == "t1"));
    assert!(parse("theorem: true").is_err(), "an anonymous theorem has no name to be referred by");
}

#[test]
fn import_forms() {
    let m = rt("import pkg.sub.leaf");
    assert!(matches!(&m.items[0], Item::Import(i)
        if i.path == ["pkg", "sub", "leaf"] && i.alias.is_none() && i.only.is_none()));
    let m = rt("import pkg as p");
    assert!(matches!(&m.items[0], Item::Import(i) if i.alias.as_deref() == Some("p")));
    let m = rt("import pkg.sub { a, b }");
    assert!(matches!(&m.items[0], Item::Import(i)
        if i.only.as_deref() == Some(&["a".to_string(), "b".to_string()][..])));
    assert!(parse("import pkg as p { a }").is_err(), "alias and selective import are exclusive");
    assert!(parse("import").is_err());
}

#[test]
fn relation_with_fundeps_and_members() {
    let m = rt("relation Batch(Input, Engine, Output) | Input, Engine -> Output | Input -> Engine {
        fn size(i: Input): Int
        fn twice(i: Input): Int = size(i) + size(i)
    }");
    let Item::Relation(r) = &m.items[0] else { panic!() };
    assert_eq!(r.params, ["Input", "Engine", "Output"]);
    assert_eq!(r.fundeps.len(), 2);
    assert_eq!(r.fundeps[0].from, ["Input", "Engine"]);
    assert_eq!(r.members.len(), 2);
}

#[test]
fn nested_instances_are_lexically_nested_with_written_leaf_names() {
    let m = rt("overlap instance Outer: Processable(Dataset, Model) where Engine = GPU {
        fn run(d: Dataset): Int = 1
        instance Inner: Batchable(Dataset) {
            fn batch_size(d: Dataset): Int = 2
            instance Innermost: Shardable(Dataset) {
            }
        }
    }");
    let Item::Instance(o) = &m.items[0] else { panic!() };
    assert!(o.overlap);
    assert_eq!((o.name.as_str(), o.relation.as_slice()), ("Outer", &["Processable".to_string()][..]));
    assert!(o.where_clause.is_some());
    let Member::Instance(inner) = &o.members[1] else { panic!() };
    // the inner instance's relation is NOT required to be declared inside the
    // outer's relation: `Batchable` is simply another relation
    assert_eq!((inner.name.as_str(), inner.relation.as_slice()), ("Inner", &["Batchable".to_string()][..]));
    assert!(matches!(&inner.members[1], Member::Instance(i) if i.name == "Innermost"));
}

#[test]
fn an_instance_needs_a_leaf_name_and_a_head() {
    assert!(parse("instance Eq(Int) {}").is_err(), "the leaf name is written, never derived");
    assert!(parse("instance E: Eq() {}").is_err(), "an instance head has at least one type");
}

#[test]
fn new_keywords_are_hard_and_backtick_quoting_round_trips() {
    for kw in ["theorem", "import", "instance", "relation", "as", "overlap", "where"] {
        assert!(parse(&format!("const {kw}: Int")).is_err(), "bare `{kw}` is reserved");
        let m = rt(&format!("const `{kw}`: Int\naxiom: `{kw}` = 0"));
        assert!(print_module(&m).contains(&format!("`{kw}`")));
    }
}

#[test]
fn elaboration_refuses_what_it_cannot_yet_check() {
    for src in [
        "theorem t: true",
        "import pkg",
        "relation R(A) {\n}",
        "instance I: R(Int) {\n}",
    ] {
        match elaborate(src) {
            Err(FaceError::Unsupported(msg)) => assert!(msg.contains("not yet elaborated"), "{msg}"),
            Err(e) => panic!("{src}: expected Unsupported, got {e}"),
            Ok(_) => panic!("{src}: elaborated, but nothing may be assumed of it"),
        }
    }
}

#[test]
fn comparison_operands_and_left_nested_implication_print_unambiguously() {
    // `(a = b) = c` must not print as the chain `a = b = c`; `(a ==> b) ==> c`
    // must not print as the right-nested `a ==> b ==> c`.
    for src in [
        "axiom: forall a b c: Int. (a = b) = (c = a)",
        "axiom: forall p q r: Bool. (p ==> q) ==> r",
        "axiom: forall p q r: Bool. p ==> (q ==> r)",
        "axiom: forall a b c: Int. a < b < c",
    ] {
        rt(src);
    }
}

#[test]
fn qualified_names_need_tight_dots() {
    // tight: one qualified name, kept as a LIST of segments
    let m = rt("axiom: P.f(x, y) and P.Sub.c = 0");
    let Item::Axiom(_, t) = &m.items[0] else { panic!() };
    let s = format!("{t:?}");
    assert!(s.contains(r#"QCall(["P", "f"]"#), "{s}");
    assert!(s.contains(r#"QVar(["P", "Sub", "c"])"#), "{s}");
    // qualified sort, in a binder and in an instance head / relation
    rt("const c: P.S");
    rt("axiom: forall x: P.S. x = x");
    let m = rt("instance I: Pkg.Eq(Pkg.S) {\n}");
    let Item::Instance(i) = &m.items[0] else { panic!() };
    assert_eq!(i.relation, ["Pkg", "Eq"]);
}

#[test]
fn a_spaced_dot_is_still_a_binder_terminator() {
    // `forall x: Int. P(x)` is unchanged, and so are `a . b`, ranges and reals
    let m = rt("axiom: forall x: Int. x = x");
    assert!(matches!(&m.items[0], Item::Axiom(..)));
    rt("axiom: forall i in 0..10. i < 10");
    rt("axiom: 1.5 < 2.0");
    assert!(parse("axiom: forall x: Int.x = x").is_err(),
        "`Int.x` is a qualified name now: rejected, never silently misread");
}

#[test]
fn a_keyword_segment_needs_backticks() {
    // bare keyword after a dot is not a segment
    assert!(parse("axiom: P.theorem = 0").is_err());
    let m = rt("axiom: P.`theorem` = 0");
    assert!(print_module(&m).contains("P.`theorem`"));
    let m = rt("axiom: `a b`.c = 0");
    assert!(print_module(&m).contains("`a b`.c"));
}

#[test]
fn qualified_names_are_refused_by_elaboration_until_imports_resolve() {
    for src in ["axiom: P.c = 0", "axiom: P.f(1) = 0", "const c: P.S"] {
        match elaborate(src) {
            Err(FaceError::Unsupported(m)) => assert!(m.contains("import resolution"), "{m}"),
            Err(e) => panic!("{src}: {e}"),
            Ok(_) => panic!("{src}: a qualified name resolved without any import"),
        }
    }
}
