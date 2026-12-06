//! # adsmt-names — the reserved namespace for generated names
//!
//! adsmt invents names in many places: the CIC→HOL lowering's binder names,
//! the lu-kb elaborator's argument and proof tokens, Skolem constants, the
//! MBQI witness, bit-blasting variables, arithmetic interface atoms, the
//! Tseitin definitions of the certificate CNF, … Every one of them used to pick
//! a spelling a user "could not type" — `x!0`, `@sk_x_0`, `%if#0%`, `__bva_0` —
//! and every one of those assumptions was false somewhere: lu-kb backtick
//! identifiers and SMT-LIB `|…|` symbols admit any text, and the native SMT-LIB
//! parser admits `@`, `%`, `!` and `_` in simple symbols. A user identifier
//! spelled like a generated name was then the SAME target variable (target
//! terms are hash-consed by name and sort), and the verdict flipped: a
//! satisfiable query came back `unsat`.
//!
//! The rule, defined once here:
//!
//! * **Generated names** start with `!` and never with `!!`
//!   ([`is_generated`]). Build them with [`generated`] / [`fresh`].
//! * **User names** are escaped where they enter a face ([`escape`]): a name
//!   that starts with `!`, or is numeral-shaped (starts with an ASCII digit, or
//!   `-` followed by one), becomes `!!` + name; every other name is unchanged.
//!   The map is injective and its image never contains a generated name, so the
//!   two populations cannot meet. Numeral-shaped names are escaped too because
//!   a numeral spelling IS a literal downstream (`5` is the integer five).
//! * Names are [`unescape`]d where they go back to the user (models,
//!   diagnostics), so a user sees their own spelling.
//!
//! User names are never rejected: Verus emits identifiers containing `@`, `%`
//! and `!`, and those are fine — only the leading `!` and the numeral shape
//! are taken.

use std::borrow::Cow;

/// The first character of every generated name.
pub const GENERATED_SIGIL: char = '!';

/// The prefix [`escape`] puts on a user name that would otherwise look
/// generated or numeral-shaped.
pub const ESCAPE_PREFIX: &str = "!!";

/// The Tseitin-definition namespace of the certificate CNF (`!tseitin!N`).
/// The certificate re-checker refuses an input atom in this namespace.
pub const TSEITIN_PREFIX: &str = "!tseitin!";

/// Is `name` in the generated namespace (`!…` but not `!!…`)?
#[must_use]
pub fn is_generated(name: &str) -> bool {
    name.starts_with(GENERATED_SIGIL) && !name.starts_with(ESCAPE_PREFIX)
}

/// Is `name` an escaped user name (`!!…`)?
#[must_use]
pub fn is_escaped(name: &str) -> bool {
    name.starts_with(ESCAPE_PREFIX)
}

/// Does `s` start like a number: an ASCII digit, or `-` then an ASCII digit?
#[must_use]
pub fn is_numeral_shaped(s: &str) -> bool {
    let b = s.as_bytes();
    match b.first() {
        Some(c) if c.is_ascii_digit() => true,
        Some(b'-') => b.get(1).is_some_and(u8::is_ascii_digit),
        _ => false,
    }
}

/// Does the user name `user` need escaping (leading `!`, or numeral-shaped)?
#[must_use]
pub fn needs_escape(user: &str) -> bool {
    user.starts_with(GENERATED_SIGIL) || is_numeral_shaped(user)
}

/// Escape a user identifier into the IR/core name space. Injective; the result
/// is never [`is_generated`] and never numeral-shaped.
#[must_use]
pub fn escape(user: &str) -> Cow<'_, str> {
    if needs_escape(user) {
        Cow::Owned(format!("{ESCAPE_PREFIX}{user}"))
    } else {
        Cow::Borrowed(user)
    }
}

/// [`escape`] into an owned `String`.
#[must_use]
pub fn escape_owned(user: &str) -> String {
    escape(user).into_owned()
}

/// The user's own spelling of an IR/core name: strips the `!!` of an escaped
/// name; any other name (generated or plain) is returned unchanged.
#[must_use]
pub fn unescape(name: &str) -> Cow<'_, str> {
    match name.strip_prefix(ESCAPE_PREFIX) {
        Some(rest) => Cow::Borrowed(rest),
        None => Cow::Borrowed(name),
    }
}

/// [`unescape`] every escaped name inside a free-text diagnostic: an `!!` at
/// the start of a token (start of text, or after whitespace or one of
/// `` ( [ { ` ' " , : | ``) is dropped once, and the rest of that token is
/// copied verbatim. Meant for messages only — a name that went through
/// [`escape`] reads as the user wrote it.
#[must_use]
pub fn unescape_in_text(text: &str) -> Cow<'_, str> {
    if !text.contains(ESCAPE_PREFIX) {
        return Cow::Borrowed(text);
    }
    let boundary = |c: char| c.is_whitespace() || "([{`'\",:|".contains(c);
    let mut out = String::with_capacity(text.len());
    let mut prev: Option<char> = None;
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if prev.is_none_or(boundary) && rest.starts_with(ESCAPE_PREFIX) {
            rest = &rest[ESCAPE_PREFIX.len()..];
            // copy the token's remaining characters without re-inspecting them
            let end = rest.find(|ch: char| ch.is_whitespace() || "()[]{}`'\",|".contains(ch));
            let end = end.unwrap_or(rest.len());
            out.push_str(&rest[..end]);
            prev = rest[..end].chars().last().or(Some('!'));
            rest = &rest[end..];
            continue;
        }
        out.push(c);
        prev = Some(c);
        rest = &rest[c.len_utf8()..];
    }
    Cow::Owned(out)
}

/// A generated name: `!` + `body`. `body` must not itself start with `!`
/// (that would make the result look escaped).
#[must_use]
pub fn generated(body: &str) -> String {
    debug_assert!(
        !body.starts_with(GENERATED_SIGIL),
        "generated-name body `{body}` must not start with `!`"
    );
    format!("{GENERATED_SIGIL}{body}")
}

/// A numbered generated name `!{tag}.{n}`.
#[must_use]
pub fn fresh(tag: &str, n: impl std::fmt::Display) -> String {
    generated(&format!("{tag}.{n}"))
}

/// The canonical positional field selector of constructor `ctor`'s `i`-th
/// field: `!sel{i}.{ctor}` (the CIC→HOL lowering registers it with the
/// engine's datatype theory; the lu-kb face postulates it so kernel terms
/// type-check). Generated, so no user symbol can spell it.
#[must_use]
pub fn selector(ctor: &str, i: usize) -> String {
    generated(&format!("sel{i}.{ctor}"))
}

/// Inverse of [`selector`]: `(ctor, i)` for an exact canonical spelling
/// (`!sel01.C` is not `!sel1.C`), else `None`.
#[must_use]
pub fn parse_selector(name: &str) -> Option<(&str, usize)> {
    let rest = name.strip_prefix("!sel")?;
    let (idx, ctor) = rest.split_once('.')?;
    let i = idx.parse::<usize>().ok()?;
    (idx == i.to_string() && !ctor.is_empty()).then_some((ctor, i))
}

/// Is `s` a valid SMT-LIB 2.6 *simple* symbol (so it can be printed bare)?
#[must_use]
pub fn is_smtlib_simple_symbol(s: &str) -> bool {
    let ok = |c: char| {
        c.is_ascii_alphanumeric() || "~!@$%^&*_-+=<>.?/".contains(c)
    };
    !s.is_empty()
        && !s.starts_with(|c: char| c.is_ascii_digit())
        && s.chars().all(ok)
}

/// The user's spelling of `name` as an SMT-LIB symbol: [`unescape`]d, and
/// `|…|`-quoted when it is not a simple symbol (e.g. a user `|5|`).
#[must_use]
pub fn smtlib_user_symbol(name: &str) -> String {
    let u = unescape(name);
    if is_smtlib_simple_symbol(&u) || u.contains('|') || u.contains('\\') {
        u.into_owned()
    } else {
        format!("|{u}|")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escape_is_injective_and_disjoint_from_generated() {
        let users = [
            "x", "x!0", "!x.0", "!!x", "5", "-3", "007", "3.0", "-", "-x", "@sk_x_0",
            "!sk.x.0", "", "!", "!!", "%if#0%", "__bva_0", "@lam:Int", "a b",
        ];
        let mut seen = std::collections::HashSet::new();
        for u in users {
            let e = escape(u).into_owned();
            assert!(!is_generated(&e), "{u} -> {e} is generated-looking");
            assert!(!is_numeral_shaped(&e), "{u} -> {e} is numeral-shaped");
            assert!(seen.insert(e.clone()), "{u} collides");
            assert_eq!(unescape(&e), u);
        }
    }

    #[test]
    fn generated_names_are_generated() {
        assert!(is_generated(&fresh("x", 0)));
        assert!(is_generated(&generated("sk.x.3")));
        assert!(is_generated("!tseitin!7"));
        assert!(!is_generated("!!x"));
        assert!(!is_generated("x!0"));
    }

    #[test]
    fn selectors_round_trip() {
        assert_eq!(selector("C", 0), "!sel0.C");
        assert_eq!(parse_selector("!sel12.a.b"), Some(("a.b", 12)));
        assert_eq!(parse_selector(&selector("!!5", 3)), Some(("!!5", 3)));
        assert_eq!(parse_selector("!sel01.C"), None);
        assert_eq!(parse_selector("C!sel0"), None);
    }

    #[test]
    fn numeral_shapes() {
        for s in ["0", "5", "-3", "3.0", "007", "5abc"] {
            assert!(is_numeral_shaped(s), "{s}");
        }
        for s in ["-", "-x", "x5", "", "!5"] {
            assert!(!is_numeral_shaped(s), "{s}");
        }
    }

    #[test]
    fn diagnostics_unescape() {
        assert_eq!(unescape_in_text("unknown constant `!!5`"), "unknown constant `5`");
        assert_eq!(unescape_in_text("(f !!!!x !!y) a!!b"), "(f !!x y) a!!b");
        assert_eq!(unescape_in_text("!match.0"), "!match.0");
    }

    #[test]
    fn smtlib_spelling() {
        assert_eq!(smtlib_user_symbol("!!5"), "|5|");
        assert_eq!(smtlib_user_symbol("!!!foo"), "!foo");
        assert_eq!(smtlib_user_symbol("x"), "x");
        assert_eq!(smtlib_user_symbol("a b"), "|a b|");
    }
}
