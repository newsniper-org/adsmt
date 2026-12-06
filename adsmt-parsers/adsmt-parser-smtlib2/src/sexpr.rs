//! S-expression lexer and parser.
//!
//! Covers the common subset used by SMT-LIB v2 and adsmt's canonical
//! certificate format: lists, symbols (identifiers / keywords),
//! string literals (with `\"` and `\\` escapes), and numeric
//! literals. Line comments start with `;`. Whitespace separates
//! tokens.

use std::fmt;
use thiserror::Error;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Token {
    LParen,
    RParen,
    /// `:keyword` form used by SMT-LIB attributes.
    Keyword(String),
    /// Identifier or unquoted symbol.
    Symbol(String),
    /// Numeric literal (integer or rational, kept as text).
    Numeric(String),
    /// `"..."` string with escapes already resolved.
    String(String),
}

/// 1-based line / column source position. Parser-native type; the
/// CLI converts to `adsmt_cert::SourceLoc` at the boundary.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Position {
    pub line: u32,
    pub column: u32,
}

impl Position {
    pub const fn new(line: u32, column: u32) -> Self {
        Self { line, column }
    }
}

/// Convert a byte offset into a 1-based (line, column) position.
/// Counts UTF-8 byte indices only; the column field is the number
/// of bytes since the last newline, not the visual column. Good
/// enough for the parser-CLI wiring where most input is ASCII.
pub fn byte_offset_to_position(input: &str, byte: usize) -> Position {
    let mut line: u32 = 1;
    let mut col: u32 = 1;
    let bytes = input.as_bytes();
    let limit = byte.min(bytes.len());
    for &b in &bytes[..limit] {
        if b == b'\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    Position::new(line, col)
}

/// Precomputed newline byte-offsets for `O(log N)` position lookup.
///
/// [`byte_offset_to_position`] scans from byte 0 on every call, so a
/// caller that resolves one position per command — as the SMT-LIB
/// parser does, one per top-level `(...)` at *growing* offsets — pays
/// `Σ offsets = O(N²)` in the input size. (Measured 2026-06-18: ~80 %
/// of a 6 k-line parse.) Build a `LineIndex` ONCE over the input, then
/// each [`LineIndex::position`] is a binary search over the newline
/// table: `O(N log N)` total. The result is byte-identical to
/// [`byte_offset_to_position`] on the same input.
#[derive(Debug, Clone)]
pub struct LineIndex {
    /// Ascending byte offsets of every `\n` in the input.
    newlines: Vec<usize>,
    len: usize,
}

impl LineIndex {
    /// Precompute the newline table for `input` (one linear pass).
    #[must_use]
    pub fn new(input: &str) -> Self {
        let newlines = input
            .bytes()
            .enumerate()
            .filter_map(|(i, b)| (b == b'\n').then_some(i))
            .collect();
        Self {
            newlines,
            len: input.len(),
        }
    }

    /// 1-based (line, column) of `byte`, byte-identical to
    /// [`byte_offset_to_position`] (column counts bytes since the last
    /// newline; the byte AT a newline belongs to the preceding line).
    #[must_use]
    pub fn position(&self, byte: usize) -> Position {
        let byte = byte.min(self.len);
        // Newlines strictly before `byte` (matches the original, which
        // never processes the byte at `byte` itself).
        let before = self.newlines.partition_point(|&p| p < byte);
        let line = before as u32 + 1;
        let line_start = if before == 0 {
            0
        } else {
            self.newlines[before - 1] + 1
        };
        let column = (byte - line_start) as u32 + 1;
        Position::new(line, column)
    }
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum ParseError {
    #[error("unexpected character {ch:?} at byte {at}")]
    UnexpectedChar { ch: char, at: usize },
    #[error("unterminated string starting at byte {0}")]
    UnterminatedString(usize),
    #[error("unexpected end of input")]
    Eof,
    #[error("unexpected closing paren at byte {0}")]
    UnexpectedClose(usize),
}

pub fn lex_sexpr(input: &str) -> Result<Vec<Token>, ParseError> {
    Ok(lex_sexpr_positioned(input)?
        .into_iter()
        .map(|(t, _)| t)
        .collect())
}

/// Lex `input` returning each token alongside its starting byte offset.
/// Use [`byte_offset_to_position`] to translate the offset into
/// 1-based line/column.
pub fn lex_sexpr_positioned(input: &str) -> Result<Vec<(Token, usize)>, ParseError> {
    let bytes = input.as_bytes();
    let mut tokens: Vec<(Token, usize)> = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i] as char;
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == ';' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let tok_start = i;
        match c {
            '(' => { tokens.push((Token::LParen, tok_start)); i += 1; }
            ')' => { tokens.push((Token::RParen, tok_start)); i += 1; }
            '"' => {
                let start = i;
                i += 1;
                let mut s = String::new();
                let mut closed = false;
                while i < bytes.len() {
                    let cc = bytes[i] as char;
                    if cc == '\\' && i + 1 < bytes.len() {
                        match bytes[i + 1] as char {
                            '"' => { s.push('"'); i += 2; }
                            '\\' => { s.push('\\'); i += 2; }
                            'n' => { s.push('\n'); i += 2; }
                            't' => { s.push('\t'); i += 2; }
                            other => { s.push(other); i += 2; }
                        }
                    } else if cc == '"' {
                        closed = true;
                        i += 1;
                        break;
                    } else {
                        s.push(cc);
                        i += 1;
                    }
                }
                if !closed {
                    return Err(ParseError::UnterminatedString(start));
                }
                tokens.push((Token::String(s), tok_start));
            }
            ':' => {
                i += 1;
                let start = i;
                while i < bytes.len() && is_symbol_char(bytes[i] as char) {
                    i += 1;
                }
                tokens.push((Token::Keyword(input[start..i].to_string()), tok_start));
            }
            '#' => {
                // rc.30 (Y4) — SMT-LIB v2 § 3.6 bit-vector literals:
                // `#x<hex>` and `#b<bin>`.  Kept verbatim (prefix
                // included) as a `Numeric` token; `convert_expr`
                // builds the `Term::bv_lit` from the prefix + digits.
                let start = i;
                i += 1; // consume '#'
                let radix_ok = i < bytes.len() && matches!(bytes[i], b'x' | b'b');
                if !radix_ok {
                    return Err(ParseError::UnexpectedChar { ch: '#', at: tok_start });
                }
                i += 1; // consume 'x' / 'b'
                while i < bytes.len() && (bytes[i] as char).is_ascii_hexdigit() {
                    i += 1;
                }
                tokens.push((Token::Numeric(input[start..i].to_string()), tok_start));
            }
            c if c.is_ascii_digit() || (c == '-' && i + 1 < bytes.len()
                && (bytes[i + 1] as char).is_ascii_digit()) => {
                let start = i;
                if c == '-' { i += 1; }
                while i < bytes.len() && {
                    let ch = bytes[i] as char;
                    ch.is_ascii_digit() || ch == '.' || ch == '/'
                } {
                    i += 1;
                }
                tokens.push((Token::Numeric(input[start..i].to_string()), tok_start));
            }
            // SMT-LIB `|quoted symbol|`: any characters but `|` and `\`.
            '|' => {
                let start = i + 1;
                let Some(len) = input[start..].find('|') else {
                    return Err(ParseError::UnexpectedChar { ch: '|', at: tok_start });
                };
                let body = &input[start..start + len];
                if body.contains('\\') {
                    return Err(ParseError::UnexpectedChar { ch: '\\', at: tok_start });
                }
                i = start + len + 1;
                tokens.push((Token::Symbol(adsmt_names::escape_owned(body)), tok_start));
            }
            c if is_symbol_start(c) => {
                let start = i;
                while i < bytes.len() && is_symbol_char(bytes[i] as char) {
                    i += 1;
                }
                // Symbols are escaped here, once (`adsmt_names::escape`): a
                // user symbol that starts with `!` (legal in a simple symbol)
                // can then never be a name the engine generates (`!sk.…`,
                // `!if.N`, …). The bare `!` is the annotation operator.
                let sym = &input[start..i];
                let sym = if sym == "!" { sym.to_string() } else { adsmt_names::escape_owned(sym) };
                tokens.push((Token::Symbol(sym), tok_start));
            }
            _ => return Err(ParseError::UnexpectedChar { ch: c, at: i }),
        }
    }
    Ok(tokens)
}

fn is_symbol_start(c: char) -> bool {
    c.is_alphabetic() || matches!(c, '_' | '+' | '-' | '*' | '/' | '<' | '>' | '=' | '!' | '?' | '$' | '%' | '&' | '^' | '~' | '@')
}

fn is_symbol_char(c: char) -> bool {
    is_symbol_start(c) || c.is_ascii_digit() || c == '.'
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SExpr {
    Symbol(String),
    Keyword(String),
    Numeric(String),
    String(String),
    List(Vec<SExpr>),
}

impl SExpr {
    pub fn as_symbol(&self) -> Option<&str> {
        if let SExpr::Symbol(s) = self { Some(s) } else { None }
    }

    pub fn as_list(&self) -> Option<&[SExpr]> {
        if let SExpr::List(xs) = self { Some(xs) } else { None }
    }

    pub fn as_numeric(&self) -> Option<&str> {
        if let SExpr::Numeric(n) = self { Some(n) } else { None }
    }

    pub fn head_symbol(&self) -> Option<&str> {
        self.as_list()?.first()?.as_symbol()
    }
}

pub fn parse_sexpr(input: &str) -> Result<SExpr, ParseError> {
    let tokens = lex_sexpr(input)?;
    let mut idx = 0;
    let e = parse_one(&tokens, &mut idx)?;
    if idx != tokens.len() {
        return Err(ParseError::UnexpectedClose(idx));
    }
    Ok(e)
}

pub fn parse_sexprs(input: &str) -> Result<Vec<SExpr>, ParseError> {
    let tokens = lex_sexpr(input)?;
    let mut idx = 0;
    let mut out = Vec::new();
    while idx < tokens.len() {
        out.push(parse_one(&tokens, &mut idx)?);
    }
    Ok(out)
}

/// Like [`parse_sexprs`] but returns each top-level form alongside the
/// byte offset of its first token. The offset is what
/// [`byte_offset_to_position`] converts into a 1-based line/column.
pub fn parse_sexprs_positioned(input: &str) -> Result<Vec<(SExpr, usize)>, ParseError> {
    let positioned = lex_sexpr_positioned(input)?;
    let tokens: Vec<Token> = positioned.iter().map(|(t, _)| t.clone()).collect();
    let offsets: Vec<usize> = positioned.iter().map(|(_, o)| *o).collect();
    let mut idx = 0;
    let mut out = Vec::new();
    while idx < tokens.len() {
        let start_offset = offsets[idx];
        let expr = parse_one(&tokens, &mut idx)?;
        out.push((expr, start_offset));
    }
    Ok(out)
}

fn parse_one(tokens: &[Token], idx: &mut usize) -> Result<SExpr, ParseError> {
    if *idx >= tokens.len() {
        return Err(ParseError::Eof);
    }
    let t = tokens[*idx].clone();
    *idx += 1;
    match t {
        Token::LParen => {
            let mut items = Vec::new();
            while *idx < tokens.len() && tokens[*idx] != Token::RParen {
                items.push(parse_one(tokens, idx)?);
            }
            if *idx >= tokens.len() {
                return Err(ParseError::Eof);
            }
            *idx += 1; // consume RParen
            Ok(SExpr::List(items))
        }
        Token::RParen => Err(ParseError::UnexpectedClose(*idx - 1)),
        Token::Symbol(s) => Ok(SExpr::Symbol(s)),
        Token::Keyword(s) => Ok(SExpr::Keyword(s)),
        Token::Numeric(s) => Ok(SExpr::Numeric(s)),
        Token::String(s) => Ok(SExpr::String(s)),
    }
}

impl fmt::Display for SExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            // the inverse of the lexer's escape: the user's spelling, `|…|`-
            // quoted when it is not a simple symbol, so a printed command
            // re-lexes to the same symbols.
            SExpr::Symbol(s) => write!(f, "{}", adsmt_names::smtlib_user_symbol(s)),
            SExpr::Keyword(s) => write!(f, ":{s}"),
            SExpr::Numeric(n) => write!(f, "{n}"),
            SExpr::String(s) => write!(f, "\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"")),
            SExpr::List(xs) => {
                write!(f, "(")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 { write!(f, " ")?; }
                    write!(f, "{x}")?;
                }
                write!(f, ")")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lex_basic_tokens() {
        let t = lex_sexpr("(declare-const x Int)").unwrap();
        assert_eq!(t.len(), 5);
        assert_eq!(t[0], Token::LParen);
        assert_eq!(t[1], Token::Symbol("declare-const".into()));
        assert_eq!(t[2], Token::Symbol("x".into()));
        assert_eq!(t[3], Token::Symbol("Int".into()));

        assert_eq!(t[4], Token::RParen);
    }

    #[test]
    fn lex_keyword_and_numeric() {
        let t = lex_sexpr(":named 42 -3 1/2").unwrap();
        assert_eq!(t, vec![
            Token::Keyword("named".into()),
            Token::Numeric("42".into()),
            Token::Numeric("-3".into()),
            Token::Numeric("1/2".into()),
        ]);
    }

    #[test]
    fn lex_string_with_escapes() {
        let t = lex_sexpr(r#""hello \"world\"\n""#).unwrap();
        assert_eq!(t, vec![Token::String("hello \"world\"\n".into())]);
    }

    #[test]
    fn comments_are_ignored() {
        let t = lex_sexpr("(a ; this is a comment\nb)").unwrap();
        assert_eq!(t.len(), 4);
    }

    #[test]
    fn parse_nested_list() {
        let e = parse_sexpr("(a (b c) d)").unwrap();
        assert_eq!(e.head_symbol(), Some("a"));
        let inner = &e.as_list().unwrap()[1];
        assert_eq!(inner.head_symbol(), Some("b"));
    }

    #[test]
    fn parse_multiple_top_level() {
        let es = parse_sexprs("(a) (b) (c)").unwrap();
        assert_eq!(es.len(), 3);
        assert_eq!(es[0].head_symbol(), Some("a"));
    }

    #[test]
    fn parse_round_trip_display() {
        let s = "(assert (and (= x 0) (< y 10)))";
        let e = parse_sexpr(s).unwrap();
        assert_eq!(e.to_string(), s);
    }

    #[test]
    fn unterminated_string_errors() {
        let r = lex_sexpr("\"unclosed");
        assert!(matches!(r, Err(ParseError::UnterminatedString(_))));
    }

    #[test]
    fn unmatched_close_errors() {
        let r = parse_sexpr(")");
        assert!(matches!(r, Err(ParseError::UnexpectedClose(_))));
    }

    #[test]
    fn byte_offset_to_position_handles_first_line() {
        let input = "abc";
        let pos = byte_offset_to_position(input, 2);
        assert_eq!(pos, Position::new(1, 3));
    }

    #[test]
    fn byte_offset_to_position_advances_on_newline() {
        let input = "abc\ndef";
        let pos = byte_offset_to_position(input, 5);
        assert_eq!(pos, Position::new(2, 2));
    }

    #[test]
    fn line_index_position_matches_linear_scan_for_every_offset() {
        // The O(N log N) LineIndex must be byte-identical to the O(N) linear
        // `byte_offset_to_position` at EVERY offset (incl. at newlines, past
        // EOF, empty input, consecutive/trailing newlines).
        for input in [
            "",
            "abc",
            "abc\ndef",
            "\n\n\nx",
            "(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n",
            "a\nbb\nccc\n\ndddd",
        ] {
            let idx = LineIndex::new(input);
            for byte in 0..=input.len() + 3 {
                assert_eq!(
                    idx.position(byte),
                    byte_offset_to_position(input, byte),
                    "mismatch at byte {byte} of {input:?}"
                );
            }
        }
    }

    #[test]
    fn lex_sexpr_positioned_records_each_token_offset() {
        let input = "(a\n b)";
        let toks = lex_sexpr_positioned(input).unwrap();
        // ( at 0, a at 1, b at 4, ) at 5
        assert_eq!(toks[0], (Token::LParen, 0));
        assert_eq!(toks[1].0, Token::Symbol("a".into()));
        assert_eq!(toks[1].1, 1);
        assert_eq!(toks[2].0, Token::Symbol("b".into()));
        assert_eq!(toks[2].1, 4);
    }

    #[test]
    fn parse_sexprs_positioned_pairs_each_form_with_its_start() {
        let input = "(a)\n(b)";
        let forms = parse_sexprs_positioned(input).unwrap();
        assert_eq!(forms.len(), 2);
        // First form starts at byte 0; second at byte 4.
        assert_eq!(forms[0].1, 0);
        assert_eq!(forms[1].1, 4);
    }

    #[test]
    fn symbols_are_escaped_and_print_back() {
        let t = lex_sexpr("(|5| !x ! |a b| @sk_x_0 |!sk.x.0|)").unwrap();
        let syms: Vec<_> = t
            .iter()
            .filter_map(|t| if let Token::Symbol(s) = t { Some(s.as_str()) } else { None })
            .collect();
        assert_eq!(syms, ["!!5", "!!!x", "!", "a b", "@sk_x_0", "!!!sk.x.0"]);
        let e = parse_sexpr("(|5| !x ! |a b| @sk_x_0 |!sk.x.0|)").unwrap();
        assert_eq!(e.to_string(), "(|5| !x ! |a b| @sk_x_0 !sk.x.0)");
        assert_eq!(parse_sexpr(&e.to_string()).unwrap(), e);
    }
}
