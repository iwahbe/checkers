//! `text!`: a diagnostic's text (`core::text::Text`), written as `format!`
//! writes a string, in which a name can't be given without its mark (SPEC
//! §6 rules 8 and 9):
//!
//! - What is put in (`{name}`, `{}`) must implement `core::text::Shown`:
//!   another `Text`, or a number. A `String` or a `&str` doesn't, so a name
//!   put in as it is doesn't compile.
//! - A name in the wording itself, between backquotes (`` `n~Nat` ``), is an
//!   example's, as a program importing only the prelude writes it: it is
//!   marked here, when `ckc` is compiled (`Marked::Prelude`).
//!
//! `format!`'s own captures (`{name}`) can be seen only by a procedural
//! macro, which is why this is a crate.

mod marked;

use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

#[proc_macro]
pub fn text(input: TokenStream) -> TokenStream {
    match expand(input) {
        Ok(t) => t,
        Err((message, at)) => {
            let error = TokenStream::from_iter([
                ident("compile_error", at),
                punct('!'),
                group(Delimiter::Parenthesis, TokenStream::from(TokenTree::Literal(Literal::string(&message)))),
            ]);
            // Each token at the mistake, so that the error is reported there.
            error.into_iter().map(|t| at_span(t, at)).collect()
        }
    }
}

type Failed = (String, Span);

fn expand(input: TokenStream) -> Result<TokenStream, Failed> {
    let mut args = split(input);
    if args.is_empty() {
        return Err(("a diagnostic's text begins with its wording, a string literal".into(), Span::call_site()));
    }
    let (wording, at) = literal(args.remove(0))?;
    let names = captures(&wording).map_err(|m| (m, at))?;
    let mut lit = Literal::string(&marked::marked(&wording, &holes(&wording)));
    lit.set_span(at);
    // `format_args!(wording, shown(&(arg)), …, name = shown(&name), …)`
    let mut out = vec![TokenTree::Literal(lit)];
    let mut given = Vec::new();
    for arg in args {
        let mut arg: Vec<TokenTree> = arg.into_iter().collect();
        out.push(punct(','));
        // `name = value`
        if let [TokenTree::Ident(n), TokenTree::Punct(eq), ..] = arg.as_slice() {
            if eq.as_char() == '=' && eq.spacing() == Spacing::Alone {
                given.push(n.to_string());
                out.extend(arg.drain(..2));
            }
        }
        out.extend(shown(arg.into_iter().collect()));
    }
    for n in names {
        if !given.contains(&n) {
            out.push(punct(','));
            out.push(ident(&n, at));
            out.push(punct('='));
            out.extend(shown(TokenStream::from(ident(&n, at))));
        }
    }
    let args = TokenStream::from_iter([ident("format_args", Span::call_site()), punct('!'), group(Delimiter::Parenthesis, out.into_iter().collect())]);
    let mut t = path(&["core", "text", "Text", "written"]);
    t.extend([group(Delimiter::Parenthesis, args)]);
    Ok(t)
}

/// `crate::core::text::shown(&(value))`
fn shown(value: TokenStream) -> TokenStream {
    let at = value.clone().into_iter().next().map_or_else(Span::call_site, |t| t.span());
    let mut t = path(&["core", "text", "shown"]);
    let value = TokenStream::from_iter([punct('&'), at_span(group(Delimiter::Parenthesis, value), at)]);
    t.extend([at_span(group(Delimiter::Parenthesis, value), at)]);
    t
}

fn path(names: &[&str]) -> TokenStream {
    let mut t = vec![ident("crate", Span::call_site())];
    for n in names {
        t.push(TokenTree::Punct(Punct::new(':', Spacing::Joint)));
        t.push(punct(':'));
        t.push(ident(n, Span::call_site()));
    }
    t.into_iter().collect()
}

fn ident(name: &str, at: Span) -> TokenTree {
    TokenTree::Ident(Ident::new(name, at))
}

fn punct(c: char) -> TokenTree {
    TokenTree::Punct(Punct::new(c, Spacing::Alone))
}

fn group(d: Delimiter, t: TokenStream) -> TokenTree {
    TokenTree::Group(Group::new(d, t))
}

fn at_span(mut t: TokenTree, at: Span) -> TokenTree {
    t.set_span(at);
    t
}

/// The macro's arguments, at the commas not inside brackets, nor inside a
/// path's type arguments (`f::<A, B>()`).
fn split(input: TokenStream) -> Vec<TokenStream> {
    let mut args: Vec<Vec<TokenTree>> = vec![Vec::new()];
    let mut angles = 0usize;
    for t in input {
        let last = args.last_mut().unwrap();
        if let TokenTree::Punct(p) = &t {
            let after_colon = matches!(last.last(), Some(TokenTree::Punct(q)) if q.as_char() == ':');
            match p.as_char() {
                '<' if after_colon || angles > 0 => angles += 1,
                '>' if angles > 0 => angles -= 1,
                ',' if angles == 0 => {
                    args.push(Vec::new());
                    continue;
                }
                _ => {}
            }
        }
        last.push(t);
    }
    if args.last().is_some_and(Vec::is_empty) {
        args.pop();
    }
    args.into_iter().map(|a| a.into_iter().collect()).collect()
}

/// The string literal `t` is, and its place.
fn literal(t: TokenStream) -> Result<(String, Span), Failed> {
    let mut ts = t.into_iter();
    let first = ts.next();
    let at = first.as_ref().map_or_else(Span::call_site, |t| t.span());
    let wrong = || ("a diagnostic's wording is a string literal; put any other text in with `{}`".to_string(), at);
    let lit = match first {
        Some(TokenTree::Literal(l)) if ts.next().is_none() => l.to_string(),
        // A literal given to a `macro_rules!` macro comes in a group.
        Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::None && ts.next().is_none() => return literal(g.stream()),
        _ => return Err(wrong()),
    };
    let text = match lit.strip_prefix('r') {
        Some(raw) => {
            let quoted = raw.trim_matches('#');
            quoted.strip_prefix('"').and_then(|s| s.strip_suffix('"')).map(str::to_string)
        }
        None => lit.strip_prefix('"').and_then(|s| s.strip_suffix('"')).and_then(unescape),
    };
    text.map(|t| (t, at)).ok_or_else(wrong)
}

/// The text a string literal's inside says.
fn unescape(s: &str) -> Option<String> {
    let mut out = String::new();
    let mut cs = s.chars().peekable();
    while let Some(c) = cs.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match cs.next()? {
            'n' => out.push('\n'),
            't' => out.push('\t'),
            'r' => out.push('\r'),
            '0' => out.push('\0'),
            c @ ('\\' | '"' | '\'') => out.push(c),
            'x' => {
                let hex: String = [cs.next()?, cs.next()?].into_iter().collect();
                out.push(char::from_u32(u32::from_str_radix(&hex, 16).ok()?)?);
            }
            'u' => {
                let hex: String = cs.by_ref().skip(1).take_while(|c| *c != '}').filter(|c| *c != '_').collect();
                out.push(char::from_u32(u32::from_str_radix(&hex, 16).ok()?)?);
            }
            // The line goes on.
            '\n' => while cs.next_if(|c| c.is_whitespace()).is_some() {},
            _ => return None,
        }
    }
    Some(out)
}

/// The names `wording` captures (`{name}`), each once.
fn captures(wording: &str) -> Result<Vec<String>, String> {
    let mut out: Vec<String> = Vec::new();
    for h in holes(wording) {
        let hole = &wording[h.0..h.1];
        let inside = &hole[1..hole.len() - 1];
        let (name, spec) = inside.split_once(':').unwrap_or((inside, ""));
        if !spec.is_empty() {
            return Err(format!("`{hole}`: a diagnostic's text puts a value in as it is shown, `{{{name}}}`"));
        }
        if name.starts_with(|c: char| c.is_alphabetic() || c == '_') && !out.iter().any(|n| n == name) {
            out.push(name.to_string());
        }
    }
    Ok(out)
}

/// Where `wording`'s holes (`{…}`) are, `{{` and `}}` left out.
fn holes(wording: &str) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(open) = wording[i..].find('{').map(|k| i + k) {
        if wording[open + 1..].starts_with('{') {
            i = open + 2;
            continue;
        }
        let Some(close) = wording[open..].find('}').map(|k| open + k + 1) else { break };
        out.push((open, close));
        i = close;
    }
    out
}
