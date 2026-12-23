//! Marking the names in a diagnostic's wording: of `text!`'s, when `ckc` is
//! compiled, and of a phrase given to `core::text::wording`, when it runs
//! (`src/core/text.rs` includes this file too).

/// The language's words, which are no declaration's name (`Kw::from_word`
/// and the operators written as words).
const KEYWORDS: &[&str] = &[
    "module", "import", "as", "export", "internal", "abstract", "transparent", "fn", "enum", "record", "type", "let", "lemma", "ensures", "proof", "have",
    "auto", "admit", "test", "match", "if", "then", "else", "do", "decreasing", "class", "instance", "forall", "partial", "ghost", "own", "when", "using",
    "par", "and", "or", "implies",
];

/// `wording`, with `holes` where something is put in, with each name in
/// it marked (`Marked::Prelude`): the words
/// between backquotes that `core::text::words` finds, not the language's
/// own.
pub fn marked(wording: &str, holes: &[(usize, usize)]) -> String {
    let mut out = String::new();
    let mut quoted = false;
    let mut literal: Option<char> = None;
    let mut before = ' ';
    let mut i = 0;
    while let Some(c) = wording[i..].chars().next() {
        if let Some(h) = holes.iter().find(|h| h.0 == i) {
            out.push_str(&wording[h.0..h.1]);
            i = h.1;
            before = '}';
            continue;
        }
        let word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
        if c == '`' {
            quoted = !quoted;
            literal = None;
        } else if quoted && literal == Some(c) {
            literal = None;
        } else if quoted && literal.is_none() && (c == '"' || c == '\'' && !word(before)) {
            literal = Some(c);
        } else if quoted && literal.is_none() && (c.is_alphabetic() || c == '_') {
            let len = wording[i..].find(|c| !word(c)).unwrap_or(wording.len() - i);
            let w = &wording[i..i + len];
            let mut after = wording[i + len..].chars();
            let qualifier = after.next() == Some('.') && after.next().is_some_and(|c| c.is_alphabetic() || c == '_' || c == '{');
            // Part of a name put in (`{x}_2`), or a hole's: `b{}`.
            let part = before == '}' || before == '.' || wording[i + len..].starts_with('{');
            if qualifier || part || w == "_" || KEYWORDS.contains(&w) {
                out.push_str(w);
            } else {
                let kind = if w.starts_with(char::is_uppercase) { "p1" } else { "p0" };
                out.push_str(&format!("\u{1}{kind}\u{2}{w}\u{3}"));
            }
            i += len;
            before = 'w';
            continue;
        }
        out.push(c);
        before = c;
        i += c.len_utf8();
    }
    out
}
