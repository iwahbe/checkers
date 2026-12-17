//! The Checkers compiler. See SPEC.md for the language definition.
//!
//! Pipeline: lex (with layout) → parse → naming lints → elaborate and
//! type-check (with the embedded standard library) → termination and usage →
//! run closed lemmas (#532, §7.2). `build` then erases the program and compiles it to
//! native code (§13, §14).

pub mod build_cache;
pub mod code_cache;
pub mod core;
pub mod diag;
pub mod doc;
pub mod elab;
pub mod json;
pub mod known;
pub mod known_cache;
pub mod lint;
pub mod literate;
pub mod native;
pub mod overlay;
pub mod phase;
pub mod persist;
pub mod pmap;
pub mod pvec;
pub mod range;
pub mod source;
pub mod stage;
pub mod syntax;
pub mod usage;
pub mod verify;

use diag::Diagnostic;
use source::SourceFile;

/// Result of checking one file.
pub struct Checked {
    pub file: SourceFile,
    pub module: syntax::ast::Module,
    pub diags: Vec<Diagnostic>,
    /// Diagnostics in standard-library modules (compiler bugs), already rendered.
    pub internal: Vec<String>,
    /// Diagnostics in imported program modules (#548), with their files.
    pub others: Vec<(String, SourceFile, Vec<Diagnostic>)>,
    /// Proof obligations in this file, and how many the prover discharged.
    pub obligations: usize,
    pub proved: usize,
    /// Terms the prover left out for a type error it found in their sorts
    /// (§7.3): 0 in a program without type errors, or checkers has a bug.
    pub ill_sorted: usize,
    /// The modules verified before, by name (#628), once looked up.
    remembered: Option<std::collections::HashMap<String, (verify::ModuleKey, verify::Remembered)>>,
}

impl Checked {
    fn all_diags(&self) -> impl Iterator<Item = &Diagnostic> {
        self.others.iter().flat_map(|o| o.2.iter()).chain(self.diags.iter())
    }

    pub fn errors(&self) -> usize {
        self.all_diags().filter(|d| d.is_error()).count() + self.internal.len()
    }

    pub fn warnings(&self) -> usize {
        self.all_diags().filter(|d| !d.is_error()).count()
    }

    /// Diagnostics in source order (imported modules first), then a one-line summary.
    pub fn report(&self) -> String {
        // Each module's diagnostics, a blank line between them and before the summary.
        let mut parts: Vec<String> = Vec::new();
        for (_, f, ds) in &self.others {
            if !ds.is_empty() {
                parts.push(diag::render_all(f, ds));
            }
        }
        if !self.diags.is_empty() {
            parts.push(diag::render_all(&self.file, &self.diags));
        }
        parts.extend(self.internal.iter().cloned());
        let mut out = parts.join("\n");
        if !out.is_empty() {
            out.push('\n');
        }
        out += &format!(
            "{}: {} error{}, {} warning{}",
            self.file.name,
            self.errors(),
            if self.errors() == 1 { "" } else { "s" },
            self.warnings(),
            if self.warnings() == 1 { "" } else { "s" },
        );
        if self.proved > 0 && self.errors() == 0 {
            out += &format!("; {} obligation{} proved", self.proved, if self.proved == 1 { "" } else { "s" });
        }
        out.push('\n');
        out
    }
}

/// Lex, parse and lint only.
pub fn parse_only(name: &str, text: &str) -> Checked {
    let file = SourceFile::new(name, text);
    let (module, mut diags) = syntax::parse_module(text);
    diags.extend(lint::naming(&module));
    Checked { file, module, diags, internal: Vec::new(), others: Vec::new(), obligations: 0, proved: 0, ill_sorted: 0, remembered: None }
}

/// The directory `import a.b` looks in for `a/b.ck` (#548): the program's own.
pub fn dir_of(name: &str) -> std::path::PathBuf {
    std::path::Path::new(name).parent().map(|p| p.to_path_buf()).unwrap_or_default()
}

/// Run every implemented phase over one source file, including its closed lemmas
/// and proofs, and those of every module it imports.
pub fn check(name: &str, text: &str) -> Checked {
    check_in(name, text, &dir_of(name))
}

/// `check`, with imported modules looked up in `dir`.
pub fn check_in(name: &str, text: &str, dir: &std::path::Path) -> Checked {
    let t = std::time::Instant::now();
    let (mut c, mut e) = elaborate(name, text, dir);
    phase_time(name, "types", t);
    if let Some((e, user)) = &mut e {
        let t = std::time::Instant::now();
        doc_comments(&mut c, e, user, dir);
        phase_time(name, "doc comments", t);
        let t = std::time::Instant::now();
        run_checks(&mut c, e, user);
        phase_time(name, "lemmas", t);
        let t = std::time::Instant::now();
        prove(&mut c, e, user);
        known_failures(&mut c, e, user);
        phase_time(name, "proofs", t);
        c.ill_sorted = e.ill_sorted.get();
    }
    c
}

/// `ckc check`'s E0273s (§8.9 *Failures*): each operation that native code
/// finds to fail when it runs, its values known when compiling, in the
/// module's functions and what they reach. Only a program that relies on
/// an `admit` can have one, so only such a program is compiled for them.
fn known_failures(c: &mut Checked, e: &elab::Elab, user: &str) {
    if e.admits.is_empty() || c.errors() > 0 || !c.internal.is_empty() {
        return;
    }
    let roots = module_functions(e, user);
    let failed = native::failures(&e.g, &roots);
    file_failed(c, e, user, failed);
}

/// The definitions of module `user` with code: `ckc stage`'s and `ckc
/// check`'s roots.
fn module_functions(e: &elab::Elab, user: &str) -> Vec<core::DefId> {
    (0..e.g.defs.len())
        .map(|d| core::DefId(d as u32))
        .filter(|d| {
            let info = &e.g.defs[d.0 as usize];
            *info.module == *user && info.body.is_some() && !core::is_type_former(&info.ty)
        })
        // A test is never compiled into a program (§17).
        .filter(|d| !e.tests.iter().any(|(_, t, _)| t == d))
        .collect()
}

/// `CHECKERS_PHASE_TIME=1`: each phase's time, for each file checked (a doc
/// comment's example too).
fn phase_time(name: &str, phase: &str, t: std::time::Instant) {
    if std::env::var_os("CHECKERS_PHASE_TIME").is_some() {
        eprintln!("{name}: {phase} {:.1} ms", t.elapsed().as_secs_f64() * 1000.0);
    }
}

/// `ckc check --json` (§15.5, #601): check `name` like `check_in`, writing
/// JSON lines to `out` as each phase ends: syntax, names and types; closed lemmas;
/// proofs. Every phase ends with a `done` line, also when an earlier phase's
/// errors mean it does nothing. Returns whether there were errors.
pub fn check_json(name: &str, text: &str, dir: &std::path::Path, out: &mut dyn FnMut(String)) -> bool {
    let main = overlay::absolute(std::path::Path::new(name));
    let (mut c, mut e) = elaborate(name, text, dir);
    let mut seen: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    let user = e.as_ref().map(|(_, u)| u.clone()).unwrap_or_default();
    emit_new(&c, e.as_ref().map(|x| &x.0), &main, "types", &mut seen, out);
    out(r#"{"kind":"done","phase":"types"}"#.to_string());
    // The index after the types phase's diagnostics, so they aren't kept
    // waiting by it.
    match &e {
        Some((e, user)) => {
            // The doc comments' code is indexed as code (#642 f): their
            // lines' comment tokens give way to its tokens.
            let samples = literate::links_and_samples(&c.file.text, &c.module, e, user).1;
            // Each code line's start: its comment marker (`#`, and `#!`
            // on a hidden line) stays a comment, the rest is code. A
            // `module` line given to a block is no line of the file.
            let covered: std::collections::HashMap<usize, usize> = samples
                .iter()
                .flat_map(|s| s.starts.iter().enumerate().filter(|(i, _)| !s.given.contains(i)).map(|(_, a)| c.file.line_byte(*a as u32)))
                .collect();
            let mut kept = |l: String| {
                let here = if l.contains(r#""class":"comment""#) { start_line(&l).and_then(|n| covered.get(&n).map(|col| (n, *col))) } else { None };
                match here {
                    None => out(l),
                    Some((n, col)) => {
                        // The comment's start column, from `"start":[n,c]`.
                        let key = format!(r#""start":[{n},"#);
                        let from = l.find(&key).and_then(|k| l[k + key.len()..].split(']').next()?.parse::<usize>().ok());
                        let path = l.split(r#""path":"#).nth(1).and_then(|r| r.split(r#","start""#).next()).unwrap_or("\"\"");
                        if let Some(c0) = from.filter(|c0| *c0 < col) {
                            out(format!(r#"{{"kind":"token","path":{path},"start":[{n},{c0}],"end":[{n},{col}],"class":"comment"}}"#));
                        }
                    }
                }
            };
            emit_index(e, user, &main, &mut kept);
            let root = e.base_dir.clone().unwrap_or_else(|| dir.to_path_buf());
            for s in &samples {
                emit_sample_index(&c.file, s, &root, &main, out);
            }
        }
        None => emit_tokens(&main, &c.file, out),
    }
    out(r#"{"kind":"done","phase":"index"}"#.to_string());
    if let Some((e, user)) = &e {
        doc_comments(&mut c, e, user, dir);
        run_checks(&mut c, e, user);
    }
    emit_new(&c, e.as_ref().map(|x| &x.0), &main, "lemmas", &mut seen, out);
    out(r#"{"kind":"done","phase":"lemmas"}"#.to_string());
    if let Some((e, user)) = &mut e {
        prove(&mut c, e, user);
        known_failures(&mut c, e, user);
    }
    emit_new(&c, e.as_ref().map(|x| &x.0), &main, "proofs", &mut seen, out);
    out(r#"{"kind":"done","phase":"proofs"}"#.to_string());
    let _ = user;
    c.errors() > 0
}

/// `ckc index` (#648): the index of every module of the package `name`'s
/// module is in, as `check --json` gives one file's: its names and tokens,
/// then `done`. The package is the directory its module's name is relative
/// to (`a/b.ck` is `a.b`, #548), and every `.ck` file under it. Names and
/// types only: nothing is run or proved.
pub fn index_json(name: &str, text: &str, out: &mut dyn FnMut(String)) {
    let main = overlay::absolute(std::path::Path::new(name));
    let (m, _) = syntax::parse_module(text);
    let depth = m.name.as_ref().map(|q| q.dotted().split('.').count()).unwrap_or(1);
    let mut root = main.parent().map(|p| p.to_path_buf()).unwrap_or_default();
    for _ in 1..depth {
        root = root.parent().map(|p| p.to_path_buf()).unwrap_or(root);
    }
    fn walk(base: &std::path::Path, dir: &std::path::Path, out: &mut Vec<String>) {
        let Ok(rd) = std::fs::read_dir(dir) else { return };
        let mut entries: Vec<_> = rd.flatten().map(|e| e.path()).collect();
        entries.sort();
        for p in entries {
            let file = p.file_name().map(|f| f.to_string_lossy().to_string()).unwrap_or_default();
            if file.starts_with('.') || file == "target" {
                continue;
            }
            if p.is_dir() {
                walk(base, &p, out);
            } else if p.extension().is_some_and(|x| x == "ck") {
                if let Ok(rel) = p.strip_prefix(base) {
                    let parts: Vec<String> = rel.with_extension("").iter().map(|c| c.to_string_lossy().to_string()).collect();
                    // Only names a module can have (§9.1).
                    if parts.iter().all(|s| s.chars().next().is_some_and(|c| c.is_ascii_lowercase()) && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')) {
                        out.push(parts.join("."));
                    }
                }
            }
        }
    }
    let mut names = Vec::new();
    walk(&root, &root, &mut names);
    let mut e = elab::Elab::new();
    e.base_dir = Some(root.clone());
    for core in elab::CORE_MODULES {
        e.load_stdlib(core);
    }
    e.index_all = Some(names.iter().cloned().collect());
    for n in &names {
        if !e.modules.contains_key(n) {
            e.load_user(n, source::Span::default());
        }
    }
    let first = names.first().cloned().unwrap_or_default();
    emit_index_all(&e, &first, out);
    // The code in their doc comments, as `check --json` indexes it (#642 f).
    for n in &names {
        let (Some(f), Some(p)) = (e.sources.get(n), e.paths.get(n)) else { continue };
        let (module, _) = syntax::parse_module(&f.text);
        for s in literate::links_and_samples(&f.text, &module, &e, n).1 {
            emit_sample_index(f, &s, &root, p, out);
        }
    }
    out(r#"{"kind":"done","phase":"index"}"#.to_string());
}

/// `ckc complete` (§15.5, #626): what can be written at byte column `col`
/// of line `line` (from 0) of `name`, as JSON lines: the span the
/// completion replaces, then each candidate in order, then `done`. The
/// names and types phase runs, with a cursor token there; nothing else.
pub fn complete_json(name: &str, text: &str, dir: &std::path::Path, line: usize, col: usize, out: &mut dyn FnMut(String)) {
    let file = SourceFile::new(name, text);
    let main = overlay::absolute(std::path::Path::new(name));
    let at = file.offset(line, col);
    if let Some(at) = at {
        if complete_in_doc(name, &file, dir, &main, at, out) {
            return;
        }
    }
    let parsed = at.and_then(|at| syntax::parse_at_cursor(text, at));
    if let Some((module, Some(place), replaced)) = parsed {
        let stem = std::path::Path::new(name).file_stem().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        let e = elab::check_module_at(&stem, &file, &module, Some(dir), Some(replaced.start));
        let user = module.name.as_ref().map(|q| q.dotted()).unwrap_or(stem);
        let (sl, sc) = file.line_byte(replaced.start);
        let (el, ec) = file.line_byte(replaced.end);
        out(format!(
            r#"{{"kind":"complete","path":{},"start":[{sl},{sc}],"end":[{el},{ec}]}}"#,
            json::string(&main.to_string_lossy())
        ));
        for c in e.candidates(&place, &user) {
            let opt = |s: &Option<String>| s.as_ref().map(|d| json::string(d)).unwrap_or_else(|| "null".into());
            out(format!(
                r#"{{"kind":"candidate","label":{},"class":"{}","detail":{},"doc":{}}}"#,
                json::string(&c.label),
                c.class,
                opt(&c.detail),
                opt(&c.doc)
            ));
        }
    }
    out(r#"{"kind":"done","phase":"complete"}"#.to_string());
}

/// The index (§15.5): each name in the file being checked, then each
/// keyword, comment, string and number in it.
/// The description of the declaration whose name starts at byte `at`: the
/// run of `#` comment lines directly above its line, without the `#` and one
/// space (#617).
pub(crate) fn doc_comment(text: &str, at: usize) -> Option<String> {
    let start = text[..at.min(text.len())].rfind('\n').map_or(0, |i| i + 1);
    let mut lines = Vec::new();
    let mut end = start;
    while end > 0 {
        let prev = text[..end - 1].rfind('\n').map_or(0, |i| i + 1);
        let line = text[prev..end - 1].trim();
        let Some(rest) = line.strip_prefix('#') else { break };
        lines.push(rest.strip_prefix(' ').unwrap_or(rest).trim_end().to_string());
        end = prev;
    }
    lines.reverse();
    let doc = lines.join("\n");
    (!doc.trim().is_empty()).then_some(doc)
}

/// The names of the index of `modules`, each at its own path.
fn emit_index_all(e: &elab::Elab, user: &str, out: &mut dyn FnMut(String)) {
    let main = e.paths.get(user).cloned().unwrap_or_default();
    emit_names(e, user, &main, out);
}

fn emit_index(e: &elab::Elab, user: &str, main: &std::path::Path, out: &mut dyn FnMut(String)) {
    emit_names(e, user, main, out);
    if let Some(f) = e.sources.get(user) {
        emit_tokens(main, f, out);
    }
}

fn emit_names(e: &elab::Elab, user: &str, main: &std::path::Path, out: &mut dyn FnMut(String)) {
    let path_of = |m: &str| -> std::path::PathBuf {
        if m == user {
            main.to_path_buf()
        } else {
            e.paths.get(m).cloned().unwrap_or_else(|| std::path::PathBuf::from(m))
        }
    };
    let pos = |m: &str, span: source::Span| -> Option<String> {
        let f = e.sources.get(m)?;
        let (sl, sc) = f.line_byte(span.start);
        let (el, ec) = f.line_byte(span.end);
        Some(format!(r#""start":[{sl},{sc}],"end":[{el},{ec}]"#))
    };
    // The names doc comments' links name (#648): occurrences too.
    let mut modules: Vec<String> = match &e.index_all {
        Some(all) => all.iter().cloned().collect(),
        None => vec![user.to_string()],
    };
    modules.sort();
    let mut links = Vec::new();
    for m in &modules {
        let Some(f) = e.sources.get(m) else { continue };
        let (module, _) = syntax::parse_module(&f.text);
        for region in literate::regions(&f.text, &module) {
            for r in literate::scan(&region).1 {
                for (span, t) in literate::link_targets(e, m, &r) {
                    links.push(elab::index::NameUse { module: m.clone(), span, what: elab::index::Use::Global(t) });
                }
            }
        }
    }
    let mut done = std::collections::HashSet::new();
    for u in e.index.iter().chain(links.iter()) {
        if !done.insert((u.module.clone(), u.span.start, u.span.end)) {
            continue;
        }
        let Some(at) = pos(&u.module, u.span) else { continue };
        let def = match e.def_of(&u.what) {
            Some((m, span)) => match pos(&m, span) {
                Some(p) => format!(r#"{{"path":{},{p}}}"#, json::string(&path_of(&m).to_string_lossy())),
                None => "null".into(),
            },
            None => "null".into(),
        };
        let doc = match e.def_of(&u.what) {
            Some((m, span)) if !matches!(u.what, elab::index::Use::Local { .. } | elab::index::Use::Module(_)) => {
                e.sources.get(&m).and_then(|f| doc_comment(&f.text, span.start as usize))
            }
            _ => None,
        };
        let type_def = match e.type_def_of(&u.what) {
            Some((m, span)) => match pos(&m, span) {
                Some(p) => format!(r#"{{"path":{},{p}}}"#, json::string(&path_of(&m).to_string_lossy())),
                None => "null".into(),
            },
            None => "null".into(),
        };
        out(format!(
            r#"{{"kind":"name","path":{},{at},"class":"{}","def":{def},"type_def":{type_def},"renamable":{},"hover":{},"doc":{}}}"#,
            json::string(&path_of(&u.module).to_string_lossy()),
            e.class_of(&u.what),
            e.renamable(&u.what, &|m: &str| m == user || e.index_all.as_ref().is_some_and(|a| a.contains(m))),
            json::string(&e.hover_of(&u.what)),
            doc.map(|d| json::string(&d)).unwrap_or_else(|| "null".into()),
        ));
    }
}

/// The keywords, comments, strings and numbers of a file (§15.5).
fn emit_tokens(path: &std::path::Path, f: &SourceFile, out: &mut dyn FnMut(String)) {
    use syntax::token::Tok;
    let (toks, comments) = syntax::lexer::tokens_and_comments(&f.text);
    let mut all: Vec<(source::Span, &str)> = toks
        .iter()
        .filter_map(|(t, span)| {
            let class = match t {
                Tok::Kw(_) => "keyword",
                Tok::Int(_) => "number",
                Tok::Byte(_) | Tok::Char(_) | Tok::Str(_) | Tok::Bytes(_) => "string",
                _ => return None,
            };
            Some((*span, class))
        })
        .collect();
    all.extend(comments.iter().map(|s| (*s, "comment")));
    all.sort_by_key(|(s, _)| s.start);
    let p = json::string(&path.to_string_lossy());
    for (span, class) in all {
        let (sl, sc) = f.line_byte(span.start);
        let (el, ec) = f.line_byte(span.end);
        out(format!(r#"{{"kind":"token","path":{p},"start":[{sl},{sc}],"end":[{el},{ec}],"class":"{class}"}}"#));
    }
}

/// The diagnostics of `c` not yet written, as JSON lines of `phase`.
fn emit_new(
    c: &Checked,
    e: Option<&elab::Elab>,
    main: &std::path::Path,
    phase: &str,
    seen: &mut std::collections::HashMap<String, usize>,
    out: &mut dyn FnMut(String),
) {
    // The path of a module's file, as `path` is for each file's own.
    let path_of = |m: &str, f: &SourceFile| e.and_then(|e| e.paths.get(m)).cloned().unwrap_or_else(|| std::path::PathBuf::from(&f.name));
    let mut files: Vec<(String, std::path::PathBuf, &SourceFile, &[Diagnostic])> = Vec::new();
    for (m, f, ds) in &c.others {
        let path = e.and_then(|e| e.paths.get(m)).cloned().unwrap_or_else(|| std::path::PathBuf::from(&f.name));
        files.push((m.clone(), path, f, ds));
    }
    files.push((String::new(), main.to_path_buf(), &c.file, &c.diags));
    for (key, path, f, ds) in files {
        let from = seen.get(&key).copied().unwrap_or(0);
        for d in ds.iter().skip(from) {
            out(diagnostic_json(phase, &path, f, d, &path_of));
        }
        seen.insert(key, ds.len());
    }
    let from = seen.get("\0internal").copied().unwrap_or(0);
    for m in c.internal.iter().skip(from) {
        let d = Diagnostic::error("internal", m.trim_end().to_string(), source::Span::new(0, 0));
        out(diagnostic_json(phase, main, &c.file, &d, &path_of));
    }
    seen.insert("\0internal".into(), c.internal.len());
}

/// One diagnostic of the file `f` at `path`; `path_of` gives another
/// module's path, for its places there.
fn diagnostic_json(
    phase: &str,
    path: &std::path::Path,
    f: &SourceFile,
    d: &Diagnostic,
    path_of: &dyn Fn(&str, &SourceFile) -> std::path::PathBuf,
) -> String {
    let (sl, sc) = f.line_byte(d.span.start);
    let (el, ec) = f.line_byte(d.span.end);
    let notes: Vec<String> = d.notes.iter().map(|n| json::string(n)).collect();
    let others: Vec<String> = d
        .secondary
        .iter()
        .filter_map(|l| {
            // A label in the diagnostic's file has no path; one in another
            // file has that file's.
            let (lf, lpath) = match (&l.module, &l.file) {
                (None, _) => (f, None),
                (Some(m), Some(lf)) => (&**lf, Some(path_of(m, lf))),
                (Some(_), None) => return None,
            };
            let ((sl, sc), (el, ec)) = (lf.line_byte(l.span.start), lf.line_byte(l.span.end));
            let at = lpath.map_or(String::new(), |p| format!(r#""path":{},"#, json::string(&p.to_string_lossy())));
            Some(format!(r#"{{{at}"start":[{sl},{sc}],"end":[{el},{ec}],"label":{}}}"#, json::string(&l.text)))
        })
        .collect();
    format!(
        r#"{{"kind":"diagnostic","phase":"{phase}","path":{},"start":[{sl},{sc}],"end":[{el},{ec}],"severity":"{}","code":"{}","message":{},"label":{},"labels":[{}],"notes":[{}],"help":{}}}"#,
        json::string(&path.to_string_lossy()),
        if d.is_error() { "error" } else { "warning" },
        d.code,
        json::string(&d.message),
        json::opt(d.label.as_deref()),
        others.join(","),
        notes.join(","),
        json::opt(d.help.as_deref()),
    )
}

/// A runtime error's text (`runtime error in \`f\`: …`) with the
/// definition it names marked, as `module` refers to it (§6 rule 8): the
/// runtime gives its name alone.
fn runtime_error_named(e: &elab::Elab, module: &str, why: String) -> String {
    // Each name it quotes (the function it is in, a type: `-` on `Nat`) as
    // the module refers to it.
    why.split('`')
        .enumerate()
        .map(|(i, seg)| if i % 2 == 1 { e.mark_written(module, seg, seg.starts_with(char::is_uppercase), &[]) } else { seg.to_string() })
        .collect::<Vec<_>>()
        .join("`")
}

/// Check and prove the standard library itself (its lemmas and postconditions).
/// Returns the rendered errors; empty when it all verifies.
pub fn check_stdlib() -> String {
    let mut e = elab::Elab::new();
    let modules = elab::stdlib::modules();
    for m in &modules {
        e.load_stdlib(m);
    }
    e.release_metas();
    let mut out = String::new();
    for (m, d) in &e.diags {
        if let Some(f) = e.sources.get(m) {
            let mut d = d.clone();
            e.finish(m, &mut d);
            out += &d.render(f);
        }
    }
    if !out.is_empty() {
        return out;
    }
    for m in &modules {
        let mut v = verify::proofs(&e, m);
        for d in &mut v.diags {
            e.finish(m, d);
        }
        if let Some(f) = e.sources.get(m) {
            out += &diag::render_all(f, &v.diags);
        }
    }
    out
}

/// The modules whose code is checked: the standard-library modules the
/// program loads and its dependencies' (#594), sorted; then its own imported
/// modules, and this one.
fn program_modules(e: &elab::Elab, user: &str) -> Vec<String> {
    let mut v = std_modules(e);
    let mut deps: Vec<String> = e.user_modules.iter().filter(|m| e.package_of(m) != ".").cloned().collect();
    deps.sort();
    v.extend(deps);
    v.extend(e.user_modules.iter().filter(|m| e.package_of(m) == ".").cloned());
    // A standard-library file checked by itself is among them already (#629).
    if !v.iter().any(|m| m == user) {
        v.push(user.to_string());
    }
    v
}

/// The standard-library modules loaded, sorted.
fn std_modules(e: &elab::Elab) -> Vec<String> {
    let mut v: Vec<String> = e.modules.keys().filter(|m| m.starts_with("std.")).cloned().collect();
    v.sort();
    v
}

/// File a diagnostic of module `m` where it belongs.
fn route(c: &mut Checked, e: &elab::Elab, user: &str, m: &str, mut d: Diagnostic) {
    e.finish(m, &mut d);
    if m == user {
        c.diags.push(d);
    } else if e.sources.contains_key(m) {
        // Imported program modules and standard-library modules alike (#603).
        match c.others.iter_mut().find(|o| o.0 == m) {
            Some(o) => o.2.push(d),
            None => {
                let f = e.sources.get(m).map(|f| SourceFile::new(f.name.clone(), f.text.clone())).unwrap_or_else(|| SourceFile::new(m, ""));
                c.others.push((m.to_string(), f, vec![d]));
            }
        }
    } else {
        c.internal.push(format!("internal error (module `{m}`, which has no source): {}\n", d.message));
    }
}

fn remembered<'a>(c: &'a mut Checked, e: &elab::Elab, user: &str) -> &'a std::collections::HashMap<String, (verify::ModuleKey, verify::Remembered)> {
    if c.remembered.is_none() {
        let mut found = std::collections::HashMap::new();
        let keys = verify::module_keys(e);
        for m in program_modules(e, user) {
            if let Some(k) = keys.get(&m) {
                if let Some(r) = verify::recall(&m, k) {
                    found.insert(m, (k.clone(), r));
                }
            }
        }
        c.remembered = Some(found);
    }
    c.remembered.as_ref().unwrap()
}

fn prove(c: &mut Checked, e: &mut elab::Elab, user: &str) {
    let known = remembered(c, e, user).clone();
    let keys = verify::module_keys(e);
    let mut fresh: Vec<(String, verify::Verified)> = Vec::new();
    let all = program_modules(e, user);
    for m in &all {
        let m = m.clone();
        // Verified before, with nothing it depends on changed: what it gave then.
        let v = match known.get(&m) {
            Some((_, r)) => verify::Verified { diags: r.warnings.clone(), proved: r.proved, asked: 0, reused: 0 },
            None => {
                let v = verify::proofs(e, &m);
                e.proofs_done(&m);
                let warnings = v.diags.iter().filter(|d| d.code == "W022").cloned().collect();
                fresh.push((m.clone(), verify::Verified { diags: warnings, proved: v.proved, asked: 0, reused: 0 }));
                v
            }
        };
        // The program's own modules: not the standard library's or dependencies'.
        if e.package_of(&m) == "." {
            c.proved += v.proved;
        }
        for d in v.diags {
            route(c, e, user, &m, d);
        }
    }
    // What the caches gave (#591, #628), on standard error.
    if std::env::var_os("CHECKERS_CACHE_STATS").is_some() {
        // Every answer of the check, those for modules proved while it
        // was loaded (§8.9) too.
        let (reused, asked) = verify::answers();
        eprintln!("cache: {reused} of {asked} Z3 answers reused");
        if verify::remembers_modules() {
            eprintln!("cache: {} of {} modules verified before", known.len(), all.len());
        }
        let (elaborated, reused, kept) = elab::kept::stats();
        eprintln!("cache: {elaborated} modules elaborated; loaded imports reused {reused} times, kept {kept} times");
    }
    // Remembered only from a check with no errors at all (#628 c).
    if c.errors() == 0 {
        for (m, v) in &fresh {
            if let Some(k) = keys.get(m) {
                verify::remember(m, k, v);
            }
        }
    }
}

/// Parse, lint and type-check; also returns the elaborator and the module name.
fn elaborate(name: &str, text: &str, dir: &std::path::Path) -> (Checked, Option<(elab::Elab, String)>) {
    let mut c = parse_only(name, text);
    // Every declaration the parser recovered is checked (#599).
    let stem = std::path::Path::new(name).file_stem().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
    let mut e = elab::check_module(&stem, &c.file, &c.module, Some(dir));
    let user = c.module.name.as_ref().map(|q| q.dotted()).unwrap_or(stem);
    for (m, d) in &e.diags {
        route(&mut c, &e, &user, m, d.clone());
    }
    let syntax: Vec<(String, source::Span)> = c.diags.iter().filter(|d| d.is_error()).map(|d| (user.clone(), d.span)).collect();
    for (m, d) in e.set_aside_broken(&syntax) {
        route(&mut c, &e, &user, &m, d);
    }
    // Unused code (#633): only when everything resolved, or a name that
    // failed to would look unused.
    if c.errors() == 0 {
        let mut own: Vec<String> = e.user_modules.iter().filter(|m| e.package_of(m) == ".").cloned().collect();
        own.push(user.clone());
        let u = e.unused(&user, &own);
        for (m, d) in u.warnings {
            route(&mut c, &e, &user, &m, d);
        }
        e.dead = u.dead;
    } else {
        // A branch near an error may look unreachable for want of what failed.
        e.probes.clear();
    }
    c.obligations = e.obligations.iter().filter(|o| o.module == user).count();
    (c, Some((e, user)))
}

/// The line a JSON line's `"start":[line,col]` gives.
fn start_line(l: &str) -> Option<usize> {
    let k = l.find(r#""start":["#)? + 9;
    l[k..].split(',').next()?.parse().ok()
}

/// A JSON line about a doc comment's code block (whose path is `from`), at
/// the block's place in `file` (path `to`); `None` for a line about the
/// `module` line the block was given.
fn remap_json(l: &str, from: &str, to: &str, file: &SourceFile, s: &literate::Sample) -> Option<String> {
    if s.given.iter().any(|g| l.contains(&format!("{from},\"start\":[{g},"))) {
        return None;
    }
    let mut rest = l;
    let mut done = String::new();
    while let Some(k) = rest.find(from) {
        done.push_str(&rest[..k]);
        done.push_str(to);
        rest = &rest[k + from.len()..];
        // `,"start":[l,c],"end":[l,c]` after the path: moved to the file.
        for key in [r#","start":["#, r#","end":["#] {
            let Some(t) = rest.strip_prefix(key) else { break };
            let Some(close) = t.find(']') else { break };
            let nums: Vec<usize> = t[..close].split(',').filter_map(|x| x.parse().ok()).collect();
            let [line, col] = nums[..] else { break };
            let (fl, fc) = file.line_byte(s.place_at(line, col) as u32);
            done.push_str(&format!("{key}{fl},{fc}]"));
            rest = &t[close + 1..];
        }
    }
    done.push_str(rest);
    Some(done)
}

/// The index of a doc comment's code block, at its place in `file` (#642 f).
fn emit_sample_index(file: &SourceFile, s: &literate::Sample, dir: &std::path::Path, main: &std::path::Path, out: &mut dyn FnMut(String)) {
    let name = format!("{}.ck", s.name);
    let marker = std::path::PathBuf::from(format!("/\u{1}doc/{name}"));
    let (_, e) = elaborate(&name, &s.text, dir);
    let Some((e, user)) = e else { return };
    let from = json::string(&marker.to_string_lossy());
    let to = json::string(&main.to_string_lossy());
    let mut remap = |l: String| {
        if let Some(x) = remap_json(&l, &from, &to, file, s) {
            out(x)
        }
    };
    emit_index(&e, &user, &marker, &mut remap);
}

/// Completion in a doc comment (#642 f): in a code block, as in code; after
/// `[` in its text, the names a link can name. `false` if `at` is in none.
fn complete_in_doc(name: &str, file: &SourceFile, dir: &std::path::Path, main: &std::path::Path, at: usize, out: &mut dyn FnMut(String)) -> bool {
    let (module, _) = syntax::parse_module(&file.text);
    let to = json::string(&main.to_string_lossy());
    let root = module.name.as_ref().map(|q| elab::program_root(dir, &q.dotted())).unwrap_or_else(|| dir.to_path_buf());
    let dir = root.as_path();
    for region in literate::regions(&file.text, &module) {
        let Some(line) = region.iter().find(|l| l.at <= at && at <= l.at + l.text.len()) else { continue };
        let (blocks, _) = literate::scan(&region);
        for (k, b) in blocks.iter().enumerate() {
            if !literate::is_checkers(&b.info) || !b.lines.iter().any(|l| l.at == line.at) {
                continue;
            }
            let s = literate::sample(b, k + 1, literate::Own::of(&module).as_ref());
            let Some(j) = s.starts.iter().rposition(|start| *start <= at) else { return false };
            let sname = format!("{}.ck", s.name);
            let from = json::string(&overlay::absolute(std::path::Path::new(&sname)).to_string_lossy());
            let mut remap = |l: String| {
                if let Some(x) = remap_json(&l, &from, &to, file, &s) {
                    out(x)
                }
            };
            complete_json(&sname, &s.text.clone(), dir, j, at - s.starts[j], &mut remap);
            return true;
        }
        // After `[` on this line: a link's name so far.
        let before = &line.text[..at - line.at];
        let Some(open) = before.rfind('[') else { return false };
        let typed = before[open + 1..].trim_start_matches('`');
        if !typed.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.') {
            return false;
        }
        let stem = std::path::Path::new(name).file_stem().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
        let e = elab::check_module(&stem, file, &module, Some(dir));
        let user = module.name.as_ref().map(|q| q.dotted()).unwrap_or(stem);
        let (l, c) = file.line_byte((at - typed.len()) as u32);
        let (el, ec) = file.line_byte(at as u32);
        out(format!(r#"{{"kind":"complete","path":{to},"start":[{l},{c}],"end":[{el},{ec}]}}"#));
        for (label, class) in literate::link_names(&e, &user) {
            out(format!(r#"{{"kind":"candidate","label":{},"class":"{class}","detail":null,"doc":null}}"#, json::string(&label)));
        }
        out(r#"{"kind":"done","phase":"complete"}"#.to_string());
        return true;
    }
    false
}

/// The doc comments' links and code (#642 e): W030–W033.
fn doc_comments(c: &mut Checked, e: &elab::Elab, user: &str, dir: &std::path::Path) {
    let (diags, samples) = literate::links_and_samples(&c.file.text, &c.module, e, user);
    c.diags.extend(diags);
    // A sample is a module of the program its module is in (#642 d).
    let root = e.base_dir.clone().unwrap_or_else(|| dir.to_path_buf());
    for s in &samples {
        c.diags.extend(literate::sample_diagnostics(s, &root, user));
    }
}

/// Run the program's closed lemmas (§7.2): each holds where its statement
/// computes to `True`.
fn run_checks(c: &mut Checked, e: &elab::Elab, user: &str) {
    // From here on native code runs the program's code: its runtime errors
    // never name another package's private functions (§6 rule 9).
    e.hide_private(user);
    // A module verified before has passed its closed lemmas (#628).
    let known: std::collections::HashSet<String> = remembered(c, e, user).keys().cloned().collect();
    let mods: Vec<String> = program_modules(e, user).into_iter().filter(|m| !known.contains(m)).collect();
    if !e.closed_lemmas.iter().any(|l| mods.contains(&l.module)) {
        return;
    }
    // Native code (#555): one in-memory module for all of this program's lemmas.
    let mut ev = native::eval::Evaluator::new(&e.g);
    let mut runs = elab::settle::Runs::default();
    let zonk = |t: &core::Tm| core::zonk_metas(&e.g, 0, t);
    for l in &e.closed_lemmas {
        let m = &l.module;
        if !mods.contains(m) {
            continue;
        }
        let pres: Vec<core::Tm> = l.pres.iter().map(zonk).collect();
        let tm = zonk(&l.tm);
        // A closed lemma runs only proved code (§13): one reaching an
        // obligation not proved, a measure's too, is set aside, and the
        // proofs phase reports it.
        if !pres.iter().chain([&tm]).all(|t| e.may_run(m, l.span, l.def, t, &mut runs)) {
            continue;
        }
        let name = e.named_def(l.def);
        let failed = |err| {
            diag::Diagnostic::error("E0261", format!("lemma `{name}` stopped with a runtime error"), l.span)
                .with_label("evaluating this failed")
                .with_note(runtime_error_named(e, m, err))
        };
        // Its preconditions first: where one is `False`, it holds.
        let mut holds = false;
        for t in &pres {
            match ev.eval(t) {
                Ok(v) => {
                    holds |= ev.is_false(v);
                    ev.release(v);
                }
                Err(err) => {
                    route(c, e, user, m, failed(err));
                    holds = true;
                }
            }
            if holds {
                break;
            }
        }
        if holds {
            continue;
        }
        match ev.eval(&tm) {
            Ok(v) if ev.is_false(v) => {
                let mut d = diag::Diagnostic::error("E0260", format!("lemma `{name}` is false"), l.span)
                    .with_label(format!("evaluates to `{}`", e.g.well_known.false_con.map_or("False".to_string(), |c| e.named_con(c))));
                if let Some((lt, rt, ty)) = &l.sides {
                    match (ev.eval(&zonk(lt)), ev.eval(&zonk(rt))) {
                        (Ok(lv), Ok(rv)) => {
                            let ty = zonk(ty);
                            d = d.with_note(format!("left side:  `{}`", ev.show_as(lv, Some(&ty)))).with_note(format!("right side: `{}`", ev.show_as(rv, Some(&ty))));
                            ev.release(lv);
                            ev.release(rv);
                        }
                        (Ok(v), Err(_)) | (Err(_), Ok(v)) => ev.release(v),
                        (Err(_), Err(_)) => {}
                    }
                }
                route(c, e, user, m, d);
            }
            Ok(v) => ev.release(v),
            Err(err) => route(c, e, user, m, failed(err)),
        }
    }
}

/// The outcome of a build that wrote no program, or of a step before it.
pub struct Ran {
    /// Diagnostics (empty when there are none).
    pub report: String,
    /// Process exit code: the program's, 2 if it didn't type-check, 70 after a runtime error.
    pub code: u8,
}

/// `checkers build`: check and prove, then write an executable.
pub fn build(name: &str, text: &str, dir: &std::path::Path, out: &std::path::Path, release: bool, tests: bool) -> Ran {
    let prepared = if tests { prepare_tests(name, text, dir, release) } else { prepare(name, text, dir, release) };
    let mut ready = match prepared {
        Ok(r) => r,
        Err(ran) => return ran,
    };
    match ready.write(out, None) {
        Ok(report) => Ran { report, code: 0 },
        Err(NotWritten::Program(ran)) => ran,
        Err(NotWritten::Tool(msg)) => Ran { report: format!("{}error: {msg}\n", ready.report()), code: 2 },
    }
}

/// A program checked and proved, ready for code generation.
pub struct Ready {
    e: elab::Elab,
    main: core::DefId,
    user: String,
    c: Checked,
    name: String,
}

/// Why `Ready::write` wrote no program.
pub enum NotWritten {
    /// The program's errors, found generating code (§8.9 *Failures*).
    Program(Ran),
    /// Another failure: linking, or writing the file.
    Tool(String),
}

impl Ready {
    /// The report so far (warnings).
    pub fn report(&self) -> String {
        shown_report(&self.c)
    }

    /// Write the program as an executable at `out`: the report (warnings).
    pub fn write(&mut self, out: &std::path::Path, code: Option<code_cache::Place>) -> Result<String, NotWritten> {
        // Linked under the file's name, without `.ck`.
        let path = std::path::Path::new(&self.name);
        let name = path.file_stem().map_or("program".into(), |n| n.to_string_lossy());
        let built = native::build(&self.e.g, self.main, &name, out, code);
        phase::report(&self.name);
        match built {
            Ok(()) => Ok(shown_report(&self.c)),
            Err(native::Stopped::Failed(failed)) => {
                file_failed(&mut self.c, &self.e, &self.user, failed);
                Err(NotWritten::Program(Ran { report: self.c.report(), code: 2 }))
            }
            Err(native::Stopped::Error(msg)) => Err(NotWritten::Tool(msg)),
        }
    }
}

/// Check and prove a program, for running it or writing it out; a release
/// build (`release`) also refuses any `admit` (§7.4, #604).
pub fn prepare(name: &str, text: &str, dir: &std::path::Path, release: bool) -> Result<Ready, Ran> {
    let (e, main, user, c) = ready_main(name, text, dir, release)?;
    // A release build relies on no `admit` anywhere in the program, its
    // dependencies or the standard library (§7.4, #604); axioms stay allowed.
    if release && !e.admits.is_empty() {
        let mut report = shown_report(&c);
        let mut admits: Vec<&elab::Admit> = e.admits.iter().collect();
        admits.sort_by(|a, b| (a.module.as_str(), a.span.start).cmp(&(b.module.as_str(), b.span.start)));
        for a in &admits {
            // What it assumes, its names as its module refers to them.
            let what = e.named_in(&a.module, &a.what);
            let d = Diagnostic::error("E0455", "a release build can't rely on an `admit`", a.span)
                .with_label(format!("assumed, not proven: {}", what.trim_start_matches("admit: ")))
                .with_help("prove it, or build without `--release`");
            report += &match e.sources.get(&a.module) {
                Some(f) => d.render(f),
                None => format!("error[E0455]: a release build can't rely on an `admit` ({}: {what})\n", a.module),
            };
            report.push('\n');
        }
        report += &format!("error: `--release` refuses this program: it relies on {} `admit`{}\n", admits.len(), if admits.len() == 1 { "" } else { "s" });
        return Err(Ran { report, code: 1 });
    }
    Ok(Ready { e, main, user, c, name: name.to_string() })
}

/// `ckc build --tests` (§17): check and prove the module, then make the
/// program of its tests, ready for code generation.
pub fn prepare_tests(name: &str, text: &str, dir: &std::path::Path, release: bool) -> Result<Ready, Ran> {
    let made: std::cell::RefCell<Option<Result<core::DefId, String>>> = std::cell::RefCell::new(None);
    let roots = |e: &mut elab::Elab, user: &str| {
        let r = e.test_program(user);
        let out = r.clone().into_iter().collect();
        *made.borrow_mut() = Some(r);
        out
    };
    let (e, user, c) = elab::with_testing(|| ready(name, text, dir, release, &roots))?;
    match made.into_inner() {
        Some(Ok(main)) => Ok(Ready { e, main, user, c, name: name.to_string() }),
        Some(Err(msg)) => Err(Ran { report: format!("{}error: {msg}\n", shown_report(&c)), code: 2 }),
        None => Err(Ran { report: shown_report(&c), code: 2 }),
    }
}

/// Check and prove a program for running: the elaborated program, `main`,
/// and the report so far (warnings). A program with any error doesn't run
/// (§7.4).
#[cfg(test)]
fn ready_to_run(name: &str, text: &str, dir: &std::path::Path, release: bool) -> Result<(elab::Elab, core::DefId, String), Ran> {
    let (e, main, _, c) = ready_main(name, text, dir, release)?;
    Ok((e, main, shown_report(&c)))
}

/// `ready_to_run`, with the program module's name and its report so far.
fn ready_main(name: &str, text: &str, dir: &std::path::Path, release: bool) -> Result<(elab::Elab, core::DefId, String, Checked), Ran> {
    let main_of = |e: &elab::Elab, user: &str| e.g.defs.iter().position(|d| *d.module == *user && &*d.name == "main").map(|m| core::DefId(m as u32));
    let (e, user, c) = ready(name, text, dir, release, &|e, user| main_of(e, user).into_iter().collect())?;
    let exported = e.modules.get(&user).is_some_and(|m| m.exported_values.contains("main"));
    let (Some(main), true) = (main_of(&e, &user), exported) else {
        return Err(Ran { report: format!("{}error: `{name}` has no exported `main` function\n", shown_report(&c)), code: 2 });
    };
    Ok((e, main, user, c))
}

/// The report of a program checked so far: empty when it has nothing to say.
fn shown_report(c: &Checked) -> String {
    if c.all_diags().next().is_none() && c.internal.is_empty() {
        String::new()
    } else {
        c.report()
    }
}

/// E0273 for each operation found to fail when it runs, its values known
/// when compiling (§8.9 *Failures*): at the operation, with the runtime
/// error, and a label at each `admit` the program relies on, as only an
/// assumption made without a proof lets a guarded operation fail. In a
/// program that relies on none, such an operation is in code that never
/// runs (a branch whose condition folding can't decide), and isn't one.
fn file_failed(c: &mut Checked, e: &elab::Elab, user: &str, failed: Vec<native::fold::Failed>) {
    if e.admits.is_empty() {
        return;
    }
    let mut admits: Vec<&elab::Admit> = e.admits.iter().collect();
    admits.sort_by(|a, b| (a.module.as_str(), a.span.start).cmp(&(b.module.as_str(), b.span.start)));
    for f in failed {
        let module = f.owner.map_or_else(|| user.to_string(), |d| e.g.defs[d.0 as usize].module.to_string());
        let span = f.at.or_else(|| f.owner.and_then(|d| e.fn_meta.get(&d)).map(|m| m.span)).unwrap_or_default();
        let why = runtime_error_named(e, &module, f.why);
        let why = why.strip_prefix("runtime error: ").unwrap_or(&why).replace("`Nat`", &format!("`{}`", e.std_named("std.core", "Nat")));
        let mut d = Diagnostic::error("E0273", format!("compile-time evaluation failed: {why}"), span)
            .with_label("this fails with the values it has when compiling")
            .with_note("an operation that can fail is proved not to, so this happens only where the program relies on an `admit`");
        for a in &admits {
            d = d.with_secondary_in(a.module.clone(), a.span, "assumed here, without a proof");
        }
        route(c, e, user, &module, d);
    }
}

/// `ready_to_run` for the code reached from `roots` (of the program's
/// module, given its name): the elaborated program, its module's name, and
/// the report so far.
fn ready(
    name: &str,
    text: &str,
    dir: &std::path::Path,
    release: bool,
    roots: &dyn Fn(&mut elab::Elab, &str) -> Vec<core::DefId>,
) -> Result<(elab::Elab, String, Checked), Ran> {
    let (mut c, e) = phase::time("types", || elaborate(name, text, dir));
    let Some((mut e, user)) = e else { return Err(Ran { report: c.report(), code: 2 }) };
    phase::time("lemmas", || run_checks(&mut c, &e, &user));
    phase::time("proofs", || prove(&mut c, &mut e, &user));
    if c.errors() > 0 || !c.internal.is_empty() {
        return Err(Ran { report: shown_report(&c), code: 2 });
    }
    // Constants known at compile time, of every type, are compiled as their
    // values, static data (§8.9): those the program reaches from its roots,
    // in a development build within a work limit when only code generation
    // wants them.
    let mut seen: std::collections::HashSet<core::DefId> = roots(&mut e, &user).into_iter().collect();
    let mut todo: Vec<core::DefId> = seen.iter().copied().collect();
    while let Some(d) = todo.pop() {
        let Some(body) = &e.g.defs[d.0 as usize].body else { continue };
        let mut ds = Vec::new();
        core::defs_in(body, &mut ds);
        for x in ds {
            if (x.0 as usize) < e.g.defs.len() && seen.insert(x) {
                todo.push(x);
            }
        }
    }
    let mut consts: Vec<core::DefId> = seen
        .into_iter()
        .filter(|d| {
            let info = &e.g.defs[d.0 as usize];
            // A value, not a function's code (a lambda, a closure that is
            // static data already) nor a type; a function too if computed
            // (`add 1`).
            matches!(&info.body, Some(b) if !matches!(b, core::Tm::Lam(..))) && !info.opaque && !core::is_type_former(&info.ty)
        })
        .collect();
    consts.sort();
    let work = if release { u64::MAX } else { elab::CODEGEN_WORK };
    e.g.release.set(release);
    phase::time("constants", || {
        let mut ev = None;
        for d in consts {
            let ty = e.g.defs[d.0 as usize].ty.clone();
            if let Some(v) = e.known_term_in(&core::Tm::Def(d), Some(&ty), work, &mut ev) {
                e.g.known.borrow_mut().insert(d, v);
            }
        }
    });
    // Every obligation is proved. Unless a fact the proofs use may be an
    // `admit`'s, assumed (§13.3), native code relies on them: the bounds
    // signatures give, and no checks of guarded operations.
    if e.admits.is_empty() {
        e.g.bounds = std::mem::take(&mut e.bounds);
        e.g.proved = true;
        // So calls on static data in native code are computed when
        // compiling too (§8.9), with the limit constants have.
        e.g.fold_work.set(Some(work));
    }
    Ok((e, user, c))
}

/// `ckc stage` (§8.9): check and prove `text`, then show each function of
/// its module as native code compiles it, with every value known when
/// compiling computed, as a release build does: small functions inlined,
/// calls specialized on known arguments and recursion on them unrolled,
/// and what is known folded. The functions' copies made for known
/// arguments follow, each named by its function and the values put in.
/// `Err` holds the report of a program with errors; `Ok`, the report
/// (warnings) and the code.
pub fn stage(name: &str, text: &str, dir: &std::path::Path) -> Result<(String, String), String> {
    let roots = |e: &mut elab::Elab, user: &str| module_functions(e, user);
    let (mut e, user, mut c) = ready(name, text, dir, true, &roots).map_err(|r| r.report)?;
    let rs = roots(&mut e, &user);
    match native::stage(&e.g, &rs) {
        Ok(shown) => Ok((shown_report(&c), shown)),
        Err(failed) => {
            file_failed(&mut c, &e, &user, failed);
            Err(c.report())
        }
    }
}

/// Run `f` on a thread with a large stack: checking recurses deeply (long
/// lists in types, deep terms).
pub fn with_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(f)
        .expect("spawn the checking thread")
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e))
}
