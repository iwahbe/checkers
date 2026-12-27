//! `ckc doc FILE`: a module's documentation as JSON lines (§15.6, #623), for
//! `checkers doc`. From the syntax tree alone, so a module with type errors
//! still has documentation:
//!
//! - `{"kind":"module","name":…,"doc":…,"public":…}`: its name, description (the
//!   comment that opens the file) and whether it gives another package
//!   something (an `export` declaration or an instance, SPEC §6 rule 11);
//! - `{"kind":"import","module":…,"as":…,"names":[…],"reexport":…}` for each
//!   import: the name the module is used by (`null` with a list, which
//!   brings none, SPEC §6 rule 15), the names its list brings in
//!   (`{"name":…,"as":…}`: there, and here), and `"export"` or `"internal"` for a re-export (SPEC §6
//!   rule 12), else `null`;
//! - `{"kind":"decl","what":…,"name":…,"line":…,"signature":…,"doc":…,"items":[…]}`
//!   for each exported declaration, in order: what it is (`fn`, `lemma`,
//!   `type`, `enum`, `record`, `let`), its signature as written, its
//!   description (#617), and for an enum or record that isn't abstract, its
//!   constructors or fields (`{"name":…,"signature":…,"doc":…}`);
//! - for each declaration re-exported with `export import` (SPEC §6 rule
//!   12), a `decl` line from its own module's text, with `"from"`, that
//!   module, and `"declared"`, its name there if it is re-exported by
//!   another (an `internal` one shown as `export`; a class's member
//!   re-exported by its own name with `"class"`, its class; a constructor
//!   re-exported without its type, or by another name, `"constructor"`
//!   with `"type"`, its type), or, where that module can't be read (another
//!   package's but `std`), `{"kind":"reexport","name":…,"module":…,"line":…}`;
//! - `{"kind":"private","name":…}` for each declaration not exported (or
//!   `internal`, which isn't public documentation), so a
//!   link to it is told apart from one to nothing (W031, #642 c).

use crate::json;
use crate::source::Span;
use crate::syntax::ast::{ClassMember, Ctor, Decl, DeclKind, Export, Import, ImportItem, Module, Reexport};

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
    decl_line(text, d, line_of(d.span.start as usize), None)
}

/// A signature as written, or, for an `internal` declaration exported by
/// a re-export (`as_export`, §6 rule 12), as if written `export`: its
/// other lines move left with its first, so what was aligned stays so.
fn signature(sig: String, as_export: bool) -> String {
    match sig.strip_prefix("internal ") {
        Some(rest) if as_export => format!("export {}", rest.replace("\n  ", "\n")),
        _ => sig,
    }
}

/// The line of declaration `d`, written in `text`, said to be at `line`;
/// `from`: the module it is re-exported from (§6 rule 12), which declares
/// it, where its description's links resolve; it is shown as exported.
fn decl_line(text: &str, d: &Decl, line: usize, from: Option<From>) -> Option<String> {
    let line_of = |_: usize| line;
    let as_export = from.is_some();
    // The name it is documented by, there and in its signature.
    let shown_as = |name: &str| from.map_or(name, |f| f.name).to_string();
    let renamed = |sig: String, name: &crate::syntax::ast::Ident| match from {
        Some(f) => f.renamed(sig, d.span.start as usize, name.span),
        None => sig,
    };
    let from = from.map(|f| f.fields()).unwrap_or_default();
    let start = d.span.start as usize;
    let end = d.span.end as usize;
    let (what, name, body, items): (&str, &crate::syntax::ast::Ident, Option<usize>, Vec<String>) = match &d.kind {
        DeclKind::Fn { name, body, decreasing, .. } => {
            let b = decreasing.as_ref().map(|e| e.span.start).unwrap_or(body.span.start);
            ("fn", name, Some(b as usize), Vec::new())
        }
        DeclKind::Lemma { name, proof, .. } => ("lemma", name, proof.as_ref().map(|p| p.span.start as usize), Vec::new()),
        DeclKind::Alias { name, .. } => ("type", name, None, Vec::new()),
        DeclKind::Enum { name, ctors, resource, .. } => {
            let items = if d.export == Export::Abstract {
                Vec::new()
            } else {
                ctors.iter().map(|c| item(text, &c.name.name, c.span.start as usize, c.span.end as usize)).collect()
            };
            ("enum", name, ctors.first().map(|c| c.span).or(*resource).map(|s| s.start as usize), items)
        }
        DeclKind::Record { name, fields, .. } => {
            let items = if d.export == Export::Abstract {
                Vec::new()
            } else {
                fields.iter().map(|f| item(text, &f.name.name, f.span.start as usize, f.span.end as usize)).collect()
            };
            ("record", name, fields.first().map(|f| f.span.start as usize), items)
        }
        DeclKind::Const { name, .. } => {
            // A long value (a table, say) is shown only by its name.
            let whole = text.get(start..end.min(text.len())).unwrap_or("").trim();
            let sig = if whole.contains('\n') || whole.len() > 100 {
                let export = whole.split(&format!("let {}", name.name)).next().unwrap_or("");
                format!("{export}let {} = …", shown_as(&name.name))
            } else {
                renamed(whole.to_string(), name)
            };
            return Some(format!(
                r#"{{"kind":"decl","what":"let","name":{},"line":{}{from},"signature":{},"doc":{},"items":[]}}"#,
                json::string(&shown_as(&name.name)),
                line_of(start),
                json::string(&signature(sig, as_export)),
                string_or_null(crate::doc_comment(text, start)),
            ));
        }
        DeclKind::Instance { .. } => return None,
        DeclKind::Class { name, members, .. } => {
            let items = members
                .iter()
                .map(|m| item(text, &m.name().name, m.span().start as usize, m.span().end as usize))
                .collect();
            let first = members.first().map(|m| m.span().start as usize);
            ("class", name, first, items)
        }
    };
    Some(format!(
        r#"{{"kind":"decl","what":"{what}","name":{},"line":{}{from},"signature":{},"doc":{},"items":[{}]}}"#,
        json::string(&shown_as(&name.name)),
        line_of(start),
        json::string(&signature(renamed(header(text, start, end, body), name), as_export)),
        string_or_null(crate::doc_comment(text, start)),
        items.join(","),
    ))
}

/// The documentation of `module` (parsed from `text`), as JSON lines.
/// `sibling` gives another module of its package by the path `module`
/// imports it by, and `None` for another package's ([`siblings`]).
pub fn lines(text: &str, module: &Module, fallback_name: &str, sibling: &dyn Fn(&str) -> Option<(String, Module)>) -> Vec<String> {
    let name = module.name.as_ref().map(|q| q.dotted()).unwrap_or_else(|| fallback_name.to_string());
    let line_of = |at: usize| text[..at.min(text.len())].matches('\n').count() + 1;
    let mut out =
        vec![format!(
            r#"{{"kind":"module","name":{},"doc":{},"public":{}}}"#,
            json::string(&name),
            string_or_null(module_doc(text)),
            crate::elab::stdlib::gives_others(module, &|p| sibling(p).map(|s| s.1))
        )];
    for i in &module.imports {
        let path = i.path.dotted();
        let used_as = string_or_null(i.qualifier().map(|q| q.name.clone()));
        let named = |n: &ImportItem| format!(r#"{{"name":{},"as":{}}}"#, json::string(&n.name.name), json::string(&n.local().name));
        let names: Vec<String> = i.items.iter().flatten().map(named).collect();
        let reexport = match i.reexport {
            Some((Reexport::Export, _)) => "\"export\"",
            Some((Reexport::Internal, _)) => "\"internal\"",
            None => "null",
        };
        out.push(format!(
            r#"{{"kind":"import","module":{},"as":{},"names":[{}],"reexport":{reexport}}}"#,
            json::string(&path),
            used_as,
            names.join(",")
        ));
    }
    out.extend(module.decls.iter().filter_map(|d| decl(text, d, &line_of)));
    // What it re-exports to every importer (§6 rule 12), each documented
    // here in full, from its own module's text, as the module's own are
    // (an `internal` one shown as `export`, since it is exported here).
    // Each once, however many times it is re-exported. One whose module
    // can't be read (another package's) is only named.
    let mut found: Vec<(usize, Found)> = Vec::new();
    for i in module.imports.iter().filter(|i| matches!(i.reexport, Some((Reexport::Export, _)))) {
        let line = line_of(i.span.start as usize);
        for f in reexported(i, sibling, &mut Vec::new()) {
            if !found.iter().any(|(_, x)| (&x.home, &x.declared, &x.name) == (&f.home, &f.declared, &f.name)) {
                found.push((line, f));
            }
        }
    }
    // The types documented here with their constructors.
    let types: Vec<(String, String)> =
        found.iter().filter(|(_, f)| matches!(f.shown, Some((_, Shown::Decl(_))))).map(|(_, f)| (f.home.clone(), f.declared.clone())).collect();
    for (line, f) in &found {
        let from = From { home: &f.home, declared: &f.declared, name: &f.name };
        out.extend(match &f.shown {
            Some((text, Shown::Decl(d))) => decl_line(text, d, *line, Some(from)),
            Some((text, Shown::Member { class, member })) => Some(member_line(text, class, member, *line, from)),
            // One by its own name is part of its type's documentation.
            Some((_, Shown::Constructor { ty, .. })) if f.name == f.declared && types.contains(&(f.home.clone(), ty.clone())) => None,
            Some((text, Shown::Constructor { ty, ctor })) => Some(constructor_line(text, ty, ctor, *line, from)),
            None => Some(format!(r#"{{"kind":"reexport","name":{},"module":{},"line":{line}}}"#, json::string(&f.declared), json::string(&f.home))),
        });
    }
    // The names not exported (`internal` ones too): a link to one is W031,
    // not W030 (#642 c).
    // A test is named apart from everything else (§17): no link names one.
    for d in module.decls.iter().filter(|d| (d.export == Export::No || d.internal) && !matches!(d.kind, DeclKind::Fn { test: true, .. })) {
        let name = match &d.kind {
            DeclKind::Fn { name, .. }
            | DeclKind::Lemma { name, .. }
            | DeclKind::Alias { name, .. }
            | DeclKind::Enum { name, .. }
            | DeclKind::Record { name, .. }
            | DeclKind::Const { name, .. }
            | DeclKind::Class { name, .. } => &name.name,
            DeclKind::Instance { .. } => continue,
        };
        out.push(format!(r#"{{"kind":"private","name":{}}}"#, json::string(name)));
    }
    out
}

/// What a name re-exported is: a declaration, or a class's function,
/// lemma or type, or a type's constructor, re-exported by its own name.
enum Shown {
    Decl(Decl),
    Member { class: String, member: ClassMember },
    Constructor { ty: String, ctor: Ctor },
}

/// A declaration re-exported: its module, its name there and the name it is
/// re-exported by, and that module's text and what it is there, unless that
/// module can't be read.
struct Found {
    home: String,
    declared: String,
    name: String,
    shown: Option<(String, Shown)>,
}

/// Where a re-exported declaration comes from (§6 rule 12): the module that
/// declares it, its name there, and the name it is documented by here.
#[derive(Clone, Copy)]
struct From<'a> {
    home: &'a str,
    declared: &'a str,
    name: &'a str,
}

impl From<'_> {
    /// The fields of a `decl` line that say it.
    fn fields(&self) -> String {
        let declared = if self.declared == self.name { "null".to_string() } else { json::string(self.declared) };
        format!(r#","from":{},"declared":{declared}"#, json::string(self.home))
    }

    /// `text`, whose byte `start` is `base` of its module's, with the name
    /// declared at `at` there as the one it is documented by.
    fn renamed(&self, text: String, base: usize, at: Span) -> String {
        let (a, b) = ((at.start as usize).wrapping_sub(base), (at.end as usize).wrapping_sub(base));
        match text.get(a..b) {
            Some(n) if n == self.declared => format!("{}{}{}", &text[..a], self.name, &text[b..]),
            _ => text,
        }
    }
}

/// The line of constructor `ctor` of type `ty`, written in `text` of
/// another module, re-exported without its type or by another name.
fn constructor_line(text: &str, ty: &str, ctor: &Ctor, line: usize, from: From) -> String {
    let (start, end) = (ctor.span.start as usize, ctor.span.end as usize);
    let sig = text.get(start..end.min(text.len())).unwrap_or("").trim_end().to_string();
    format!(
        r#"{{"kind":"decl","what":"constructor","name":{},"line":{line}{},"type":{},"signature":{},"doc":{},"items":[]}}"#,
        json::string(from.name),
        from.fields(),
        json::string(ty),
        json::string(&from.renamed(sig, start, ctor.name.span)),
        string_or_null(crate::doc_comment(text, start)),
    )
}

/// The line of class `class`'s function, lemma or type `member`, written
/// in `text` of module `from`, re-exported by its own name (§6 rule 12),
/// at `line`: documented as the class documents it, with its class.
fn member_line(text: &str, class: &str, member: &ClassMember, line: usize, from: From) -> String {
    let what = match member {
        ClassMember::Fn { .. } => "fn",
        ClassMember::Lemma { .. } => "lemma",
        ClassMember::Type { .. } => "type",
    };
    let span = member.span();
    let body = match member {
        ClassMember::Fn { default: Some(d), .. } => Some(d.body.span.start as usize),
        _ => None,
    };
    format!(
        r#"{{"kind":"decl","what":"{what}","name":{},"line":{line}{},"class":{},"signature":{},"doc":{},"items":[]}}"#,
        json::string(from.name),
        from.fields(),
        json::string(class),
        json::string(&from.renamed(header(text, span.start as usize, span.end as usize, body), span.start as usize, member.name().span)),
        string_or_null(crate::doc_comment(text, span.start as usize)),
    )
}

/// The name a declaration declares.
fn decl_name(d: &Decl) -> Option<&str> {
    match &d.kind {
        // A test has no name in scope (§17).
        DeclKind::Fn { test: true, .. } => None,
        DeclKind::Fn { name: n, .. }
        | DeclKind::Lemma { name: n, .. }
        | DeclKind::Alias { name: n, .. }
        | DeclKind::Enum { name: n, .. }
        | DeclKind::Record { name: n, .. }
        | DeclKind::Const { name: n, .. }
        | DeclKind::Class { name: n, .. } => Some(&n.name),
        DeclKind::Instance { .. } => None,
    }
}

/// Module `path` and its text: another module of the package
/// (`sibling`), or the standard library's, which is read wherever it is
/// re-exported.
fn module_at(path: &str, sibling: &dyn Fn(&str) -> Option<(String, Module)>) -> Option<(String, Module)> {
    sibling(path).or_else(|| path.starts_with("std.").then(|| crate::elab::stdlib::std_sibling_text(path)).flatten())
}

/// The declaration that `name` is in module `path`, through its re-exports
/// (§6 rule 12). `seen` holds the names looked for already, by module.
fn declared_through(path: &str, name: &str, sibling: &dyn Fn(&str) -> Option<(String, Module)>, seen: &mut Vec<(String, String)>) -> Option<Found> {
    let key = (path.to_string(), name.to_string());
    if seen.contains(&key) {
        return None;
    }
    seen.push(key);
    let (text, m) = module_at(path, sibling)?;
    let found = |shown: Shown| Some(Found { home: path.to_string(), declared: name.to_string(), name: name.to_string(), shown: Some((text.clone(), shown)) });
    if let Some(d) = m.decls.iter().find(|d| decl_name(d) == Some(name)) {
        return found(Shown::Decl(d.clone()));
    }
    for d in &m.decls {
        match &d.kind {
            // A class's member, which its module exports with its class (§9.8).
            DeclKind::Class { name: class, members, .. } => {
                if let Some(member) = members.iter().find(|mb| mb.name().name == name) {
                    return found(Shown::Member { class: class.name.to_string(), member: member.clone() });
                }
            }
            // A constructor, which its module exports with its type.
            DeclKind::Enum { name: ty, ctors, .. } => {
                if let Some(ctor) = ctors.iter().find(|c| c.name.name == name) {
                    return found(Shown::Constructor { ty: ty.name.to_string(), ctor: ctor.clone() });
                }
            }
            _ => {}
        }
    }
    m.imports.iter().filter(|i| i.reexport.is_some()).find_map(|i| {
        let theirs = match &i.items {
            Some(items) => &items.iter().find(|n| n.local().name == name)?.name.name,
            None if matches!(i.reexport, Some((Reexport::Export, _))) => name,
            None => return None,
        };
        declared_through(&i.path.dotted(), theirs, sibling, seen)
    })
}

/// What import `i` re-exports to every importer, by the names it gives.
/// `seen` holds the modules re-exported whole already.
fn reexported(i: &Import, sibling: &dyn Fn(&str) -> Option<(String, Module)>, seen: &mut Vec<String>) -> Vec<Found> {
    let path = i.path.dotted();
    let Some(items) = &i.items else { return exported_by(&path, sibling, seen) };
    items
        .iter()
        .map(|n| {
            let theirs = &n.name.name;
            let found = declared_through(&path, theirs, sibling, &mut Vec::new());
            let found = found.unwrap_or_else(|| Found { home: path.clone(), declared: theirs.clone(), name: String::new(), shown: None });
            Found { name: n.local().name.clone(), ..found }
        })
        .collect()
}

/// Everything module `path` exports to every importer, as `export import
/// path` re-exports it: its `export` declarations, then what it
/// re-exports so. `seen` holds the modules listed already.
fn exported_by(path: &str, sibling: &dyn Fn(&str) -> Option<(String, Module)>, seen: &mut Vec<String>) -> Vec<Found> {
    if seen.iter().any(|s| s == path) {
        return Vec::new();
    }
    seen.push(path.to_string());
    let Some((text, m)) = module_at(path, sibling) else { return Vec::new() };
    let own = m.decls.iter().filter(|d| d.export != Export::No && !d.internal).filter_map(|d| {
        let name = decl_name(d)?.to_string();
        Some(Found { home: path.to_string(), declared: name.clone(), name, shown: Some((text.clone(), Shown::Decl(d.clone()))) })
    });
    let mut out: Vec<Found> = own.collect();
    for i in m.imports.iter().filter(|i| matches!(i.reexport, Some((Reexport::Export, _)))) {
        out.extend(reexported(i, sibling, seen));
    }
    out
}

/// Another module of a package by the path a module imports it by, and
/// its text (`None` for another package's), for [`lines`].
pub type Siblings = Box<dyn Fn(&str) -> Option<(String, Module)>>;

/// The other modules of the package of the module `name` in the file
/// `path`, for [`lines`]: the standard library's if it is `std`'s
/// (`std.x`), else the files under its package's directory, the one
/// `path` is in less the module's own directories (`a/b.ck` declares
/// `module a.b`, §6 rule 5). An import of `std` or of a dependency is of
/// another package.
pub fn siblings(path: &std::path::Path, name: &str) -> Siblings {
    if name.starts_with("std.") {
        return Box::new(crate::elab::stdlib::std_sibling_text);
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
        crate::overlay::read(&file).ok().map(|text| {
            let m = crate::syntax::parse_module(&text).0;
            (text.to_string(), m)
        })
    })
}
