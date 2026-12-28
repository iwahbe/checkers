//! Lexer: characters → raw tokens → logical lines with INDENT/DEDENT (§9.1, #515).

use super::token::{Kw, Op, TemplatePart, Tok, Token};
use crate::core::{verbatim, wording, Text};
use crate::diag::Diagnostic;
use crate::source::Span;

struct Raw {
    tok: Tok,
    span: Span,
    space_before: bool,
    first_on_line: bool,
    /// Byte column of the token on its line (spaces only before it if first_on_line).
    col: usize,
}

pub fn lex(text: &str) -> (Vec<Token>, Vec<Diagnostic>) {
    let mut lx = RawLexer { src: text.as_bytes(), text, pos: 0, line_start: 0, diags: Vec::new(), comments: Vec::new(), last_lname_end: None };
    let raws = lx.run();
    let mut diags = lx.diags;
    let toks = layout(raws, text.len(), &mut diags);
    (toks, diags)
}

/// The name the cursor stands as when completing (#626): no identifier
/// written in a file can have a `$`.
pub const CURSOR: &str = "$cursor";

/// `lex`, with a cursor token at byte `at` (#626 c): the word the cursor is
/// in or at the end of is replaced by it, or it is inserted. Also the span
/// of the word it replaced (empty when inserted). None if `at` is in a comment, a literal or
/// past the end.
pub fn lex_with_cursor(text: &str, at: usize) -> Option<(Vec<Token>, Vec<Diagnostic>, Span)> {
    if at > text.len() || !text.is_char_boundary(at) {
        return None;
    }
    let mut lx = RawLexer { src: text.as_bytes(), text, pos: 0, line_start: 0, diags: Vec::new(), comments: Vec::new(), last_lname_end: None };
    let mut raws = lx.run();
    if lx.comments.iter().any(|c| (c.start as usize) < at && at <= c.end as usize) {
        return None;
    }
    let cursor = Tok::LName(CURSOR.to_string());
    let replaced;
    match raws.iter().position(|r| (r.span.start as usize) < at && at <= r.span.end as usize) {
        Some(i) if matches!(raws[i].tok, Tok::LName(_) | Tok::UName(_) | Tok::Kw(_)) => {
            // The whole word, also what follows the cursor.
            replaced = raws[i].span;
            raws[i].tok = cursor;
        }
        Some(i) if at < raws[i].span.end as usize => return None, // inside a literal or an operator
        _ => {
            let line_start = text[..at].rfind('\n').map_or(0, |i| i + 1);
            let first_on_line = text[line_start..at].bytes().all(|b| b == b' ');
            let space_before = at == 0 || matches!(text.as_bytes()[at - 1], b' ' | b'\n' | b'\r' | b'\t');
            let i = raws.iter().position(|r| r.span.start as usize >= at).unwrap_or(raws.len());
            // A token later on the cursor's line is no longer first on it.
            if first_on_line {
                if let Some(r) = raws.get_mut(i) {
                    if !text[at..r.span.start as usize].contains('\n') {
                        r.first_on_line = false;
                    }
                }
            }
            raws.insert(i, Raw { tok: cursor, span: Span::new(at, at), space_before, first_on_line, col: at - line_start });
            replaced = Span::new(at, at);
        }
    }
    let mut diags = lx.diags;
    let toks = layout(raws, text.len(), &mut diags);
    Some((toks, diags, replaced))
}

/// The tokens as written (no layout tokens) and the comments, for
/// highlighting (§15.5).
pub fn tokens_and_comments(text: &str) -> (Vec<(Tok, Span)>, Vec<Span>) {
    let mut lx = RawLexer { src: text.as_bytes(), text, pos: 0, line_start: 0, diags: Vec::new(), comments: Vec::new(), last_lname_end: None };
    let raws = lx.run();
    (raws.into_iter().map(|r| (r.tok, r.span)).collect(), lx.comments)
}

struct RawLexer<'a> {
    src: &'a [u8],
    text: &'a str,
    pos: usize,
    line_start: usize,
    diags: Vec<Diagnostic>,
    comments: Vec<Span>,
    /// Where the last token ended, if it was a lower-case name: a `"`
    /// there starts a template (#132).
    last_lname_end: Option<usize>,
}

impl<'a> RawLexer<'a> {
    /// Is the `-` at `pos` a sign: white space, the line's start, `(`, `[`,
    /// `{` or `,` before it, and something other than white space or a
    /// closing bracket after it?
    fn sign_here(&self) -> bool {
        let before = if self.pos == 0 { None } else { Some(self.src[self.pos - 1]) };
        let after = self.src.get(self.pos + 1).copied();
        let open_before = matches!(before, None | Some(b' ' | b'\t' | b'\n' | b'\r' | b'(' | b'[' | b'{' | b','));
        let glued_after = !matches!(after, None | Some(b' ' | b'\t' | b'\n' | b'\r' | b')' | b']' | b'}' | b','));
        open_before && glued_after
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn peek_at(&self, n: usize) -> Option<u8> {
        self.src.get(self.pos + n).copied()
    }

    fn err(&mut self, msg: Text, start: usize, end: usize) {
        self.diags.push(Diagnostic::error("E0001", msg, Span::new(start, end)));
    }

    fn run(&mut self) -> Vec<Raw> {
        let mut out = Vec::new();
        let mut first_on_line = true;
        let mut space_before = true;
        let mut leading_ws_ok = true;
        while let Some(c) = self.peek() {
            match c {
                b'\n' => {
                    self.pos += 1;
                    self.line_start = self.pos;
                    first_on_line = true;
                    space_before = true;
                    leading_ws_ok = true;
                    continue;
                }
                b' ' | b'\r' => {
                    self.pos += 1;
                    space_before = true;
                    continue;
                }
                b'\t' => {
                    if first_on_line && leading_ws_ok {
                        self.err(wording("tabs are not allowed in indentation; use spaces"), self.pos, self.pos + 1);
                        leading_ws_ok = false;
                    }
                    self.pos += 1;
                    space_before = true;
                    continue;
                }
                b'#' => {
                    let start = self.pos;
                    while let Some(c) = self.peek() {
                        if c == b'\n' {
                            break;
                        }
                        self.pos += 1;
                    }
                    self.comments.push(Span::new(start, self.pos));
                    continue;
                }
                _ => {}
            }
            let start = self.pos;
            let col = start - self.line_start;
            let tok = self.token();
            let end = self.pos;
            let tok = tok.unwrap_or(Tok::Error);
            out.push(Raw { tok, span: Span::new(start, end), space_before, first_on_line, col });
            first_on_line = false;
            space_before = false;
        }
        out
    }

    /// Lex one token starting at `self.pos`. Returns None after reporting an error.
    fn token(&mut self) -> Option<Tok> {
        let tok = self.token_inner();
        self.last_lname_end = matches!(tok, Some(Tok::LName(_))).then_some(self.pos);
        tok
    }

    fn token_inner(&mut self) -> Option<Tok> {
        let c = self.peek().unwrap();
        let start = self.pos;
        // Prefixed literals: c'…' and b"…"
        if c == b'c' && self.peek_at(1) == Some(b'\'') {
            self.pos += 2;
            return self.char_lit(start);
        }
        if c == b'b' && self.peek_at(1) == Some(b'"') {
            self.pos += 2;
            return self.string_lit(start, true).map(Tok::Bytes);
        }
        if c.is_ascii_alphabetic() || c == b'_' {
            while let Some(c) = self.peek() {
                if c.is_ascii_alphanumeric() || c == b'_' {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            let word = &self.text[start..self.pos];
            if let Some(kw) = Kw::from_word(word) {
                return Some(Tok::Kw(kw));
            }
            return Some(match word {
                "and" => Tok::Op(Op::And),
                "or" => Tok::Op(Op::Or),
                "implies" => Tok::Op(Op::Implies),
                _ if c.is_ascii_uppercase() => Tok::UName(word.to_string()),
                _ => Tok::LName(word.to_string()),
            });
        }
        if c.is_ascii_digit() {
            return self.number(start);
        }
        if c == b'\'' {
            self.pos += 1;
            return self.byte_lit(start);
        }
        if c == b'"' {
            self.pos += 1;
            // Glued to a name before it: a template (#132).
            if self.last_lname_end == Some(start) {
                return self.template_lit(start);
            }
            return self.string_lit(start, false).map(|b| Tok::Str(String::from_utf8(b).unwrap()));
        }
        if c >= 0x80 {
            let ch = self.text[start..].chars().next().unwrap();
            self.pos += ch.len_utf8();
            self.err(text!("unexpected character `{}`", verbatim(ch)), start, self.pos);
            return None;
        }
        let two = |a: u8, b: u8| c == a && self.peek_at(1) == Some(b);
        let (tok, len) = if two(b'+', b'+') {
            (Tok::Op(Op::Concat), 2)
        } else if two(b':', b':') {
            (Tok::Op(Op::Cons), 2)
        } else if two(b'=', b'=') {
            (Tok::Op(Op::EqEq), 2)
        } else if two(b'!', b'=') {
            (Tok::Op(Op::Ne), 2)
        } else if two(b'<', b'=') {
            (Tok::Op(Op::Le), 2)
        } else if two(b'>', b'=') {
            (Tok::Op(Op::Ge), 2)
        } else if two(b'-', b'>') {
            (Tok::Arrow, 2)
        } else if two(b'<', b'-') {
            (Tok::LArrow, 2)
        } else {
            let t = match c {
                b'+' => Tok::Op(Op::Add),
                // A sign when nothing it could subtract from is glued
                // before it and its operand is glued after it (#657).
                b'-' if self.sign_here() => Tok::Neg,
                b'-' => Tok::Op(Op::Sub),
                b'*' => Tok::Op(Op::Mul),
                b'/' => Tok::Op(Op::Div),
                b'%' => Tok::Op(Op::Rem),
                b'<' => Tok::Op(Op::Lt),
                b'>' => Tok::Op(Op::Gt),
                b'$' => Tok::Op(Op::Dollar),
                b'.' => Tok::Op(Op::Dot),
                b'(' => Tok::LParen,
                b')' => Tok::RParen,
                b'[' => Tok::LBracket,
                b']' => Tok::RBracket,
                b'{' => Tok::LBrace,
                b'}' => Tok::RBrace,
                b',' => Tok::Comma,
                b':' => Tok::Colon,
                b'~' => Tok::Tilde,
                b'\\' => Tok::Backslash,
                b'|' => Tok::Pipe,
                b'=' => Tok::Eq,
                _ => {
                    self.pos += 1;
                    self.err(text!("unexpected character `{}`", verbatim(c as char)), start, self.pos);
                    return None;
                }
            };
            (t, 1)
        };
        self.pos += len;
        Some(tok)
    }

    fn number(&mut self, start: usize) -> Option<Tok> {
        let hex = self.peek() == Some(b'0') && matches!(self.peek_at(1), Some(b'x') | Some(b'X'));
        if hex {
            self.pos += 2;
        }
        let digits_start = self.pos;
        while let Some(c) = self.peek() {
            let ok = if hex { c.is_ascii_hexdigit() } else { c.is_ascii_digit() };
            if ok || c == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        // A number glued to letters (`12ab`) is an error, not two tokens.
        let mut bad = false;
        while let Some(c) = self.peek() {
            if c.is_ascii_alphanumeric() || c == b'_' {
                bad = true;
                self.pos += 1;
            } else {
                break;
            }
        }
        let digits: String = self.text[digits_start..self.pos].chars().filter(|c| *c != '_').collect();
        if bad || digits.is_empty() {
            self.err(text!("invalid number literal `{}`", verbatim(&self.text[start..self.pos])), start, self.pos);
            return None;
        }
        Some(Tok::Int(if hex { format!("0x{}", digits.to_ascii_lowercase()) } else { digits }))
    }

    /// The line (or the file) ends `n` bytes on: at a `\n`, or a `\r\n`'s `\r`.
    fn line_ends_at(&self, n: usize) -> bool {
        match self.peek_at(n) {
            None | Some(b'\n') => true,
            Some(b'\r') => self.peek_at(n + 1) == Some(b'\n'),
            _ => false,
        }
    }

    /// The next byte, or None where the line ends (`line_ends_at`).
    fn peek_in_line(&self) -> Option<u8> {
        if self.line_ends_at(0) { None } else { self.peek() }
    }

    /// At a literal's `\`: the line ends after it. A newline is never
    /// escaped, so the literal is unterminated there.
    fn backslash_ends_line(&self) -> bool {
        self.line_ends_at(1)
    }

    /// Parse one escape after a backslash. `kind` controls which escapes are allowed.
    /// Returns the escaped code point (values > 0x10FFFF never occur).
    /// Never at the end of a line (`backslash_ends_line`).
    fn escape(&mut self, kind: LitKind) -> Option<u32> {
        let esc_start = self.pos - 1;
        let c = self.peek().expect("an escape at the end of a line is the literal's end");
        // The whole character after the backslash, however many bytes it is.
        let ch = self.text[self.pos..].chars().next().unwrap();
        self.pos += ch.len_utf8();
        let v = match c {
            b'n' => 0x0a,
            b'r' => 0x0d,
            b't' => 0x09,
            b'0' => 0,
            b'\\' => b'\\' as u32,
            b'\'' => b'\'' as u32,
            b'"' => b'"' as u32,
            b'x' => {
                let h = &self.text.get(self.pos..self.pos + 2).unwrap_or("");
                let v = u32::from_str_radix(h, 16).ok().filter(|_| h.len() == 2);
                let Some(v) = v else {
                    self.err(wording("`\\x` must be followed by two hex digits"), esc_start, self.pos);
                    return None;
                };
                self.pos += 2;
                if v > 0x7f && matches!(kind, LitKind::String | LitKind::Char) {
                    self.err(
                        wording("`\\x` escapes above 0x7f are only allowed in byte and bytes literals; use `\\u{…}`"),
                        esc_start,
                        self.pos,
                    );
                    return None;
                }
                v
            }
            b'u' => {
                if kind == LitKind::Byte {
                    self.err(wording("`\\u{…}` is not allowed in a byte literal"), esc_start, self.pos);
                    return None;
                }
                if self.peek() != Some(b'{') {
                    self.err(wording("expected `{` after `\\u`"), esc_start, self.pos);
                    return None;
                }
                self.pos += 1;
                let hs = self.pos;
                while self.peek().is_some_and(|c| c.is_ascii_hexdigit()) {
                    self.pos += 1;
                }
                let h = &self.text[hs..self.pos];
                if self.peek() != Some(b'}') || h.is_empty() || h.len() > 6 {
                    self.err(wording("expected 1–6 hex digits and `}` in `\\u{…}`"), esc_start, self.pos);
                    return None;
                }
                self.pos += 1;
                let v = u32::from_str_radix(h, 16).unwrap();
                if char::from_u32(v).is_none() {
                    self.err(text!("`\\u{{{}}}` is not a Unicode scalar value", verbatim(h)), esc_start, self.pos);
                    return None;
                }
                v
            }
            _ => {
                self.err(text!("unknown escape `\\{}`", verbatim(ch)), esc_start, self.pos);
                return None;
            }
        };
        Some(v)
    }

    fn byte_lit(&mut self, start: usize) -> Option<Tok> {
        let v = match self.peek_in_line() {
            None | Some(b'\'') => {
                self.err(wording("empty or unterminated byte literal"), start, self.pos);
                return None;
            }
            Some(b'\\') if self.backslash_ends_line() => {
                self.pos += 1;
                self.err(wording("empty or unterminated byte literal"), start, self.pos);
                return None;
            }
            Some(b'\\') => {
                self.pos += 1;
                match self.escape(LitKind::Byte) {
                    Some(v) => v,
                    None => {
                        self.skip_to_quote(b'\'');
                        return None;
                    }
                }
            }
            Some(c) if c >= 0x80 => {
                let ch = self.text[self.pos..].chars().next().unwrap();
                self.pos += ch.len_utf8();
                self.skip_to_quote(b'\'');
                self.err(
                    text!("`'{ch}'` is not a byte: byte literals hold one ASCII character; use `c'{ch}'` for a Char", ch = verbatim(ch)),
                    start,
                    self.pos,
                );
                return None;
            }
            Some(c) => {
                self.pos += 1;
                c as u32
            }
        };
        if self.peek() != Some(b'\'') {
            self.skip_to_quote(b'\'');
            self.err(wording("byte literal must contain exactly one character; use `\"…\"` for a String"), start, self.pos);
            return None;
        }
        self.pos += 1;
        Some(Tok::Byte(v as u8))
    }

    fn char_lit(&mut self, start: usize) -> Option<Tok> {
        let ch = match self.peek_in_line() {
            None | Some(b'\'') => {
                self.err(wording("empty or unterminated char literal"), start, self.pos);
                return None;
            }
            Some(b'\\') if self.backslash_ends_line() => {
                self.pos += 1;
                self.err(wording("empty or unterminated char literal"), start, self.pos);
                return None;
            }
            Some(b'\\') => {
                self.pos += 1;
                match self.escape(LitKind::Char) {
                    Some(v) => char::from_u32(v).unwrap(),
                    None => {
                        self.skip_to_quote(b'\'');
                        return None;
                    }
                }
            }
            Some(_) => {
                let ch = self.text[self.pos..].chars().next().unwrap();
                self.pos += ch.len_utf8();
                ch
            }
        };
        if self.peek() != Some(b'\'') {
            self.skip_to_quote(b'\'');
            self.err(wording("char literal must contain exactly one character"), start, self.pos);
            return None;
        }
        self.pos += 1;
        Some(Tok::Char(ch))
    }

    fn skip_to_quote(&mut self, q: u8) {
        while let Some(c) = self.peek() {
            if self.line_ends_at(0) {
                return;
            }
            self.pos += 1;
            if c == q {
                return;
            }
        }
    }

    /// After the opening quote. Returns UTF-8 bytes (strings) or raw bytes (bytes literals).
    fn string_lit(&mut self, start: usize, bytes: bool) -> Option<Vec<u8>> {
        let kind = if bytes { LitKind::Bytes } else { LitKind::String };
        let mut out = Vec::new();
        let mut ok = true;
        loop {
            match self.peek_in_line() {
                None => {
                    self.err(wording("unterminated string literal"), start, self.pos);
                    return None;
                }
                Some(b'"') => {
                    self.pos += 1;
                    break;
                }
                Some(b'\\') if self.backslash_ends_line() => {
                    // The literal is unterminated: the end of the line reports it.
                    self.pos += 1;
                }
                Some(b'\\') => {
                    self.pos += 1;
                    // `\xNN` is one byte; every other escape is a character,
                    // written as its UTF-8 bytes.
                    let raw = self.peek() == Some(b'x');
                    match self.escape(kind) {
                        Some(v) if raw => out.push(v as u8),
                        Some(v) => {
                            let mut buf = [0u8; 4];
                            out.extend_from_slice(char::from_u32(v).unwrap().encode_utf8(&mut buf).as_bytes());
                        }
                        None => ok = false,
                    }
                }
                Some(c) => {
                    out.push(c);
                    self.pos += 1;
                }
            }
        }
        ok.then_some(out)
    }
}

impl<'a> RawLexer<'a> {
    /// A template, after its opening quote (#132): text as in a string,
    /// `{{` and `}}` for braces, and holes `{…}` lexed as tokens.
    fn template_lit(&mut self, start: usize) -> Option<Tok> {
        let mut parts = Vec::new();
        let mut text = Vec::new();
        let mut text_start = self.pos;
        let mut ok = true;
        let flush = |parts: &mut Vec<TemplatePart>, text: &mut Vec<u8>, from: usize, to: usize| {
            if !text.is_empty() {
                parts.push(TemplatePart::Text(String::from_utf8(std::mem::take(text)).unwrap(), Span::new(from, to)));
            }
        };
        loop {
            match self.peek_in_line() {
                None => {
                    self.err(wording("unterminated string literal"), start, self.pos);
                    return None;
                }
                Some(b'"') => {
                    flush(&mut parts, &mut text, text_start, self.pos);
                    self.pos += 1;
                    break;
                }
                Some(b'\\') if self.backslash_ends_line() => {
                    // The literal is unterminated: the end of the line reports it.
                    self.pos += 1;
                }
                Some(b'\\') => {
                    self.pos += 1;
                    match self.escape(LitKind::String) {
                        Some(v) => {
                            let mut buf = [0u8; 4];
                            text.extend_from_slice(char::from_u32(v).unwrap().encode_utf8(&mut buf).as_bytes());
                        }
                        None => ok = false,
                    }
                }
                Some(b'{') if self.peek_at(1) == Some(b'{') => {
                    text.push(b'{');
                    self.pos += 2;
                }
                Some(b'}') if self.peek_at(1) == Some(b'}') => {
                    text.push(b'}');
                    self.pos += 2;
                }
                Some(b'}') => {
                    self.diags.push(
                        Diagnostic::error("E0005", wording("a `}` in a template is written `}}`"), Span::new(self.pos, self.pos + 1))
                            .with_label(text!("no hole is open here"))
                            .with_help(wording("write `}}` for the character `}`")),
                    );
                    self.pos += 1;
                    ok = false;
                }
                Some(b'{') => {
                    flush(&mut parts, &mut text, text_start, self.pos);
                    let hole = self.hole()?;
                    parts.push(hole);
                    text_start = self.pos;
                }
                Some(c) => {
                    text.push(c);
                    self.pos += 1;
                }
            }
        }
        self.last_lname_end = None;
        ok.then_some(Tok::Template(parts))
    }

    /// A template's hole, at its `{`: the tokens up to the `}` that closes
    /// it. None if the line ends first.
    fn hole(&mut self) -> Option<TemplatePart> {
        let open = self.pos;
        self.pos += 1;
        self.last_lname_end = None;
        let mut toks = Vec::new();
        let mut depth = 0usize;
        let mut space_before = false;
        let unclosed = |lx: &mut Self| {
            lx.diags.push(
                Diagnostic::error("E0006", text!("this hole is never closed"), Span::new(open, open + 1))
                    .with_label(text!("the hole opened here"))
                    .with_help(wording("close it with `}`, or write `{{` for the character `{`")),
            );
            None
        };
        loop {
            match self.peek_in_line() {
                None => return unclosed(self),
                Some(b' ' | b'\t' | b'\r') => {
                    self.pos += 1;
                    space_before = true;
                    self.last_lname_end = None;
                    continue;
                }
                Some(b'}') if depth == 0 => {
                    self.pos += 1;
                    return Some(TemplatePart::Hole(toks, Span::new(open, self.pos)));
                }
                Some(b'#') => {
                    // Not a comment: the hole would never close.
                    self.diags.push(
                        Diagnostic::error("E0001", text!("a comment can't be written inside a hole"), Span::new(self.pos, self.pos + 1))
                            .with_help(wording("close the hole with `}` first; a comment ends the line")),
                    );
                    self.pos += 1;
                    toks.push(Token { tok: Tok::Error, span: Span::new(self.pos - 1, self.pos), space_before });
                    space_before = false;
                    continue;
                }
                _ => {}
            }
            let start = self.pos;
            let errors = self.diags.len();
            let tok = self.token();
            // A string in the hole that runs to the end of the line: the
            // hole is what was left open (`"a{x"`).
            let unterminated = self.diags[errors..].iter().any(|d| d.message.starts_with("unterminated"));
            if unterminated && self.line_ends_at(0) {
                self.diags.truncate(errors);
                return unclosed(self);
            }
            match tok {
                Some(Tok::LParen | Tok::LBracket | Tok::LBrace) => depth += 1,
                Some(Tok::RParen | Tok::RBracket | Tok::RBrace) => depth = depth.saturating_sub(1),
                _ => {}
            }
            toks.push(Token { tok: tok.unwrap_or(Tok::Error), span: Span::new(start, self.pos), space_before });
            space_before = false;
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LitKind {
    Byte,
    Char,
    String,
    Bytes,
}

fn is_binop(t: &Tok) -> bool {
    matches!(t, Tok::Op(_) | Tok::Pipe)
}

/// The previous line ends in a way that continues onto the next line.
fn continues_after(t: &Tok) -> bool {
    // Not `.`: a name must follow it on the same line (#526), and `p.` while
    // typing shouldn't take in the next line (#626 e).
    (is_binop(t) && !matches!(t, Tok::Op(Op::Dot))) || matches!(t, Tok::Comma)
}

/// A keyword that starts a line and never stands inside brackets: a line
/// starting with one closes brackets left open (#626 e).
fn never_bracketed(t: &Tok) -> bool {
    matches!(
        t,
        Tok::Kw(
            Kw::Module
                | Kw::Import
                | Kw::Export
                | Kw::Internal
                | Kw::Fn
                | Kw::Partial
                | Kw::Enum
                | Kw::Record
                | Kw::Type
                | Kw::Lemma
                | Kw::Class
                | Kw::Instance
                | Kw::Test
                | Kw::Let
                | Kw::Have
                | Kw::When
                | Kw::Ensures
                | Kw::Proof
                | Kw::Decreasing
        )
    )
}

/// The next line starts in a way that continues the previous line.
fn continues_before(t: &Tok) -> bool {
    is_binop(t) || matches!(t, Tok::Colon)
}

fn layout(raws: Vec<Raw>, eof: usize, diags: &mut Vec<Diagnostic>) -> Vec<Token> {
    let mut out: Vec<Token> = Vec::with_capacity(raws.len() + raws.len() / 4);
    // Open blocks: each one's column, and whether a continuation line
    // opened it (the block is indented past that line).
    let mut indents: Vec<(usize, bool)> = vec![(0, false)];
    // Open brackets: the closer, where it opened, and its line's indentation.
    let mut open: Vec<(Tok, Span, usize)> = Vec::new();
    let mut line_col = 0;
    // The last physical line: its column, and whether it continued a logical line.
    let (mut phys_col, mut phys_cont) = (0, false);
    let mut have_line = false;
    for raw in raws {
        // A line at or left of the first open bracket's line, starting
        // with a keyword that never stands inside brackets, closes them.
        if raw.first_on_line && !open.is_empty() && raw.col <= open[0].2 && never_bracketed(&raw.tok) {
            let (_, at, _) = &open[0];
            let (what, closer) = match open[0].0 {
                Tok::RBracket => (text!("`[`"), text!("`]`")),
                Tok::RBrace => (wording("`{`"), wording("`}`")),
                _ => (text!("`(`"), text!("`)`")),
            };
            diags.push(
                Diagnostic::error("E0004", text!("{what} is never closed"), *at)
                    .with_label(text!("opened here"))
                    .with_help(text!("add the {closer} that closes it")),
            );
            let end = out.last().map(|t| t.span.end).unwrap_or(0);
            while let Some((closer, _, _)) = open.pop() {
                out.push(Token { tok: closer, span: Span::empty_at(end), space_before: false });
            }
        }
        if raw.first_on_line && open.is_empty() {
            let prev = out.last().map(|t| &t.tok);
            // A keyword that only starts a line never continues one. A sign
            // (`-1`, #657) isn't an operator, so a line starting with one
            // starts a new logical line.
            let cont = have_line && !never_bracketed(&raw.tok) && (prev.is_some_and(continues_after) || continues_before(&raw.tok));
            if !cont {
                if have_line {
                    let at = out.last().unwrap().span.end;
                    out.push(Token { tok: Tok::Newline, span: Span::empty_at(at), space_before: false });
                }
                line_col = raw.col;
                let here = Span::empty_at(raw.span.start);
                let top = indents.last().unwrap().0;
                if raw.col > top {
                    if !have_line {
                        diags.push(Diagnostic::error("E0002", text!("unexpected indentation at start of file"), raw.span));
                    } else {
                        indents.push((raw.col, phys_cont && raw.col > phys_col));
                        out.push(Token { tok: Tok::Indent, span: here, space_before: true });
                    }
                } else if raw.col < top {
                    let mut last = (top, false);
                    while raw.col < indents.last().unwrap().0 {
                        last = indents.pop().unwrap();
                        out.push(Token { tok: Tok::Dedent, span: here, space_before: true });
                    }
                    if raw.col != indents.last().unwrap().0 && last.1 {
                        // Back out of a block a continuation line opened (a
                        // `match` among a signature's constraints), to a
                        // column inside its logical line's block: the line
                        // opens a new block of that logical line (its body).
                        out.push(Token { tok: Tok::Newline, span: here, space_before: false });
                        out.push(Token { tok: Tok::Indent, span: here, space_before: true });
                        indents.push((raw.col, false));
                    } else if raw.col != indents.last().unwrap().0 {
                        diags.push(
                            Diagnostic::error("E0003", text!("unindent does not match any outer indentation level"), raw.span)
                                .with_label(text!("this line's indentation")),
                        );
                        // Recover: the line stays in the innermost block it is indented inside.
                        out.pop();
                        indents.push(last);
                    }
                }
            }
            phys_cont = cont;
        } else if raw.first_on_line {
            // Inside brackets: continues its logical line.
            phys_cont = true;
        }
        if raw.first_on_line {
            phys_col = raw.col;
        }
        match raw.tok {
            Tok::LParen => open.push((Tok::RParen, raw.span, line_col)),
            Tok::LBracket => open.push((Tok::RBracket, raw.span, line_col)),
            Tok::LBrace => open.push((Tok::RBrace, raw.span, line_col)),
            Tok::RParen | Tok::RBracket | Tok::RBrace => {
                open.pop();
            }
            _ => {}
        }
        have_line = true;
        out.push(Token { tok: raw.tok, span: raw.span, space_before: raw.space_before });
    }
    let end = Span::empty_at(eof as u32);
    if have_line {
        out.push(Token { tok: Tok::Newline, span: end, space_before: false });
    }
    while indents.len() > 1 {
        indents.pop();
        out.push(Token { tok: Tok::Dedent, span: end, space_before: true });
    }
    out.push(Token { tok: Tok::Eof, span: end, space_before: true });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> String {
        let (toks, diags) = lex(src);
        assert!(diags.is_empty(), "{diags:?}");
        toks.iter()
            .map(|t| match &t.tok {
                Tok::Newline => "NL".to_string(),
                Tok::Indent => "IN".to_string(),
                Tok::Dedent => "DE".to_string(),
                Tok::Eof => "EOF".to_string(),
                Tok::LName(s) | Tok::UName(s) | Tok::Int(s) => s.clone(),
                Tok::Byte(b) => format!("'{}'", *b as char),
                other => other.to_string().trim_matches('`').to_string(),
            })
            .collect::<Vec<_>>()
            .join(" ")
    }

    #[test]
    fn blocks() {
        assert_eq!(kinds("fn f x\n    x\n"), "fn f x NL IN x NL DE EOF");
    }

    #[test]
    fn continuation_rules() {
        // trailing comma, leading operator, leading colon, inside brackets
        assert_eq!(kinds("a,\n  b\n"), "a , b NL EOF");
        assert_eq!(kinds("a\n  + b\n"), "a + b NL EOF");
        assert_eq!(kinds("f x\n  : c\n"), "f x : c NL EOF");
        assert_eq!(kinds("(a\nb)\n"), "( a b ) NL EOF");
        // trailing -> opens a block
        assert_eq!(kinds("p ->\n    e\n"), "p -> NL IN e NL DE EOF");
        // a block a continuation line opens, then the logical line's own block
        assert_eq!(kinds("f a,\n  b ->\n    c\n d\n"), "f a , b -> NL IN c NL DE NL IN d NL DE EOF");
        // a leading operator at the logical line's own indentation starts a line
        assert_eq!(kinds("0 -> a\n-1 -> b\n"), "0 -> a NL - 1 -> b NL EOF");
    }

    #[test]
    fn literals() {
        let (toks, _) = lex("'\"' c'é' \"'\" b\"\\xff\" 0x1F 1_000");
        let t: Vec<_> = toks.into_iter().map(|t| t.tok).collect();
        assert_eq!(t[0], Tok::Byte(b'"'));
        assert_eq!(t[1], Tok::Char('é'));
        assert_eq!(t[2], Tok::Str("'".into()));
        assert_eq!(t[3], Tok::Bytes(vec![0xff]));
        assert_eq!(t[4], Tok::Int("0x1f".into()));
        assert_eq!(t[5], Tok::Int("1000".into()));
    }

    #[test]
    fn glued() {
        let (toks, _) = lex("v.stop f . g a[i] f [i]");
        let sp: Vec<_> = toks.iter().map(|t| t.space_before).collect();
        // v . stop f . g a [ i ] f [ i ]
        assert_eq!(&sp[..6], &[true, false, false, true, true, true]);
        assert!(!sp[7]); // [ in a[i]
        assert!(sp[11]); // [ in f [i]
    }
}
