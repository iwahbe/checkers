//! `ckc doc FILE`: a module's documentation as JSON lines (§15.6, #623), for
//! `checkers doc`. From the syntax tree alone, so a module with type errors
//! still has documentation:
//!
//! - `{"kind":"module","name":…,"doc":…,"public":…}`: its name, description (the
//!   comment that opens the file) and whether it gives another package
//!   something (an `export` declaration or an instance, SPEC §6 rule 11);
//! - `{"kind":"import","module":…,"as":…,"names":[…]}` for each import: the
//!   name the module is used by, and the names it brings in unqualified;
//! - `{"kind":"decl","what":…,"name":…,"line":…,"signature":…,"doc":…,"items":[…]}`
//!   for each exported declaration, in order: what it is (`fn`, `lemma`,
//!   `type`, `enum`, `record`, `let`), its signature as written, its
//!   description (#617), and for an enum or record that isn't abstract, its
//!   constructors or fields (`{"name":…,"signature":…,"doc":…}`);
//! - `{"kind":"private","name":…}` for each declaration not exported (or
//!   `internal`, which isn't public documentation), so a
//!   link to it is told apart from one to nothing (W031, #642 c).

use crate::json;
use crate::syntax::ast::{Decl, DeclKind, Export, Module};

/// The source from `start` up to the line where `body` starts (all of it
/// without a body), without the comment lines that end it.
fn header(text: &str, start: usize, end: usize, body: Option<usize>) -> String {
    // A body where the declaration ends isn't written (a class's function).
    let stop = match body.filter(|&b| b < end) {
        Some(b) => {
            let b = b.min(text.len());
            match text.get(start..b).and_then(|h| h.rfind('\n')) {
                Some(k) => start + k,
                None => b,
            }
        }
        None => end.min(text.len()),
    };
    let mut lines: Vec<&str> = text.get(start..stop).unwrap_or("").lines().collect();
    while lines.len() > 1
        && lines.last().is_some_and(|l| l.trim().is_empty() || l.trim_start().starts_with('#') || l.trim() == "proof")
    {
        lines.pop();
    }
    lines.join("\n").trim_end().to_string()
}

/// The module's description: the run of comment lines that opens the file,
/// without a leading `NAME.ck — ` (how files here name themselves).
fn module_doc(text: &str) -> Option<String> {
    let mut lines = Vec::new();
    for l in text.lines() {
        let t = l.trim();
        let Some(rest) = t.strip_prefix('#') else { break };
        lines.push(rest.strip_prefix(' ').unwrap_or(rest).trim_end().to_string());
    }
    if let Some(first) = lines.first_mut() {
        if let Some(k) = first.find(".ck — ") {
            if !first[..k].contains(' ') {
                let rest = &first[k + ".ck — ".len()..];
                let mut cs = rest.chars();
                *first = match cs.next() {
                    Some(c) => c.to_uppercase().collect::<String>() + cs.as_str(),
                    None => String::new(),
                };
            }
        }
    }
    let doc = lines.join("\n");
    (!doc.trim().is_empty()).then_some(doc)
}

fn string_or_null(s: Option<String>) -> String {
    s.map(|s| json::string(&s)).unwrap_or_else(|| "null".into())
}

fn item(text: &str, name: &str, start: usize, end: usize) -> String {
    format!(
        r#"{{"name":{},"signature":{},"doc":{}}}"#,
        json::string(name),
        json::string(text.get(start..end.min(text.len())).unwrap_or("").trim()),
        string_or_null(crate::doc_comment(text, start)),
    )
}

/// One declaration's line, if it is exported and documented at all.
fn decl(text: &str, d: &Decl, line_of: &dyn Fn(usize) -> usize) -> Option<String> {
    // An `internal` declaration isn't public documentation (§6 rule 10).
    if d.export == Export::No || d.internal {
        return None;
    }
    let start = d.span.start as usize;
    let end = d.span.end as usize;
    let (what, name, body, items): (&str, &str, Option<usize>, Vec<String>) = match &d.kind {
        DeclKind::Fn { name, body, decreasing, .. } => {
            let b = decreasing.as_ref().map(|e| e.span.start).unwrap_or(body.span.start);
            ("fn", &name.name, Some(b as usize), Vec::new())
        }
        DeclKind::Lemma { name, proof, .. } => ("lemma", &name.name, proof.as_ref().map(|p| p.span.start as usize), Vec::new()),
        DeclKind::Alias { name, .. } => ("type", &name.name, None, Vec::new()),
        DeclKind::Enum { name, ctors, .. } => {
            let items = if d.export == Export::Abstract {
                Vec::new()
            } else {
                ctors.iter().map(|c| item(text, &c.name.name, c.span.start as usize, c.span.end as usize)).collect()
            };
            ("enum", &name.name, ctors.first().map(|c| c.span.start as usize), items)
        }
        DeclKind::Record { name, fields, .. } => {
            let items = if d.export == Export::Abstract {
                Vec::new()
            } else {
                fields.iter().map(|f| item(text, &f.name.name, f.span.start as usize, f.span.end as usize)).collect()
            };
            ("record", &name.name, fields.first().map(|f| f.span.start as usize), items)
        }
        DeclKind::Const { name, .. } => {
            // A long value (a table, say) is shown only by its name.
            let whole = text.get(start..end.min(text.len())).unwrap_or("").trim();
            let sig = if whole.contains('\n') || whole.len() > 100 {
                let export = whole.split(&format!("let {}", name.name)).next().unwrap_or("");
                format!("{export}let {} = …", name.name)
            } else {
                whole.to_string()
            };
            return Some(format!(
                r#"{{"kind":"decl","what":"let","name":{},"line":{},"signature":{},"doc":{},"items":[]}}"#,
                json::string(&name.name),
                line_of(start),
                json::string(&sig),
                string_or_null(crate::doc_comment(text, start)),
            ));
        }
        DeclKind::Check { .. } | DeclKind::Instance { .. } => return None,
        DeclKind::Class { name, members, .. } => {
            let items = members
                .iter()
                .map(|m| item(text, &m.name().name, m.span().start as usize, m.span().end as usize))
                .collect();
            let first = members.first().map(|m| m.span().start as usize);
            ("class", &name.name, first, items)
        }
    };
    Some(format!(
        r#"{{"kind":"decl","what":"{what}","name":{},"line":{},"signature":{},"doc":{},"items":[{}]}}"#,
        json::string(name),
        line_of(start),
        json::string(&header(text, start, end, body)),
        string_or_null(crate::doc_comment(text, start)),
        items.join(","),
    ))
}

/// The documentation of `module` (parsed from `text`), as JSON lines.
/// `sibling` gives another module of its package by the path `module`
/// imports it by, and `None` for another package's ([`siblings`]).
pub fn lines(text: &str, module: &Module, fallback_name: &str, sibling: &dyn Fn(&str) -> Option<Module>) -> Vec<String> {
    let name = module.name.as_ref().map(|q| q.dotted()).unwrap_or_else(|| fallback_name.to_string());
    let line_of = |at: usize| text[..at.min(text.len())].matches('\n').count() + 1;
    let mut out =
        vec![format!(
            r#"{{"kind":"module","name":{},"doc":{},"public":{}}}"#,
            json::string(&name),
            string_or_null(module_doc(text)),
            crate::elab::stdlib::gives_others(module, sibling)
        )];
    for i in &module.imports {
        let path = i.path.dotted();
        let used_as = match &i.alias {
            Some(a) => a.name.to_string(),
            None => i.path.parts.last().map(|p| p.name.to_string()).unwrap_or_default(),
        };
        let names: Vec<String> = i.items.iter().flatten().map(|n| json::string(&n.name)).collect();
        out.push(format!(
            r#"{{"kind":"import","module":{},"as":{},"names":[{}]}}"#,
            json::string(&path),
            json::string(&used_as),
            names.join(",")
        ));
    }
    out.extend(module.decls.iter().filter_map(|d| decl(text, d, &line_of)));
    // The names not exported (`internal` ones too): a link to one is W031,
    // not W030 (#642 c).
    for d in module.decls.iter().filter(|d| d.export == Export::No || d.internal) {
        let name = match &d.kind {
            DeclKind::Fn { name, .. }
            | DeclKind::Lemma { name, .. }
            | DeclKind::Alias { name, .. }
            | DeclKind::Enum { name, .. }
            | DeclKind::Record { name, .. }
            | DeclKind::Const { name, .. }
            | DeclKind::Class { name, .. } => &name.name,
            DeclKind::Check { .. } | DeclKind::Instance { .. } => continue,
        };
        out.push(format!(r#"{{"kind":"private","name":{}}}"#, json::string(name)));
    }
    out
}

/// Another module of a package by the path a module imports it by
/// (`None` for another package's), for [`lines`].
pub type Siblings = Box<dyn Fn(&str) -> Option<Module>>;

/// The other modules of the package of the module `name` in the file
/// `path`, for [`lines`]: the standard library's if it is `std`'s
/// (`std.x`), else the files under its package's directory, the one
/// `path` is in less the module's own directories (`a/b.ck` declares
/// `module a.b`, §6 rule 5). An import of `std` or of a dependency is of
/// another package.
pub fn siblings(path: &std::path::Path, name: &str) -> Siblings {
    if name.starts_with("std.") {
        return Box::new(crate::elab::stdlib::std_sibling);
    }
    let mut base = path.parent().map(|p| p.to_path_buf()).unwrap_or_default();
    for _ in 1..name.split('.').count() {
        base.pop();
    }
    Box::new(move |imported: &str| {
        let first = imported.split('.').next().unwrap_or("");
        if first == "std" || crate::elab::stdlib::packages().dirs.contains_key(first) {
            return None;
        }
        let file = base.join(imported.split('.').collect::<std::path::PathBuf>().with_extension("ck"));
        crate::overlay::read(&file).ok().map(|text| crate::syntax::parse_module(&text).0)
    })
}
