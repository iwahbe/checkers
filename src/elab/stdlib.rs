//! The standard library: the package `std`, read from disk (#603).
//!
//! `ckc` finds it through `CHECKERS_STD`, else `../lib/checkers/std` from
//! its own directory (an installation), else the `stdlib/` of the source
//! tree it was built from (builds from the source tree; a release build
//! sets `CHECKERS_RELEASE` at compile time to leave this out). Module
//! `std.a.b` is the file `a/b.ck` there.

use super::Elab;
use crate::syntax::ast::{DeclKind, Export, Expr, ExprKind, Module};
use crate::diag::Diagnostic;
use crate::source::SourceFile;
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::{Mutex, OnceLock};

/// The module whose exports every module outside `std` imports (§6 rule 13).
pub const PRELUDE: &str = "std.prelude";

/// The packages of this build (#594, #608): set once from `ckc`'s
/// `--package` and `--uses` flags.
#[derive(Default, Clone, Debug)]
pub struct Packages {
    /// Each dependency's directory.
    pub dirs: HashMap<String, PathBuf>,
    /// The packages each package may import; `.` is the program's own.
    pub uses: HashMap<String, Vec<String>>,
}

static PACKAGES: OnceLock<Packages> = OnceLock::new();

/// Set this build's packages (once, before checking).
pub fn set_packages(p: Packages) {
    let _ = PACKAGES.set(p);
}

pub fn packages() -> &'static Packages {
    PACKAGES.get_or_init(Packages::default)
}

/// The places looked in, in order.
fn candidates() -> Vec<PathBuf> {
    let mut out = Vec::new();
    if let Some(d) = std::env::var_os("CHECKERS_STD") {
        out.push(PathBuf::from(d));
        return out;
    }
    if let Some(dir) = std::env::current_exe().ok().and_then(|e| e.parent().map(|p| p.to_path_buf())) {
        out.push(dir.join("..").join("lib").join("checkers").join("std"));
    }
    if option_env!("CHECKERS_RELEASE").is_none() {
        out.push(PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/stdlib")));
    }
    out
}

/// The standard library's directory, or why there is none.
pub fn dir() -> Result<PathBuf, String> {
    static DIR: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    DIR.get_or_init(|| {
        let cs = candidates();
        cs.iter().find(|d| crate::overlay::is_file(&d.join("prelude.ck"))).cloned().ok_or_else(|| {
            let looked: Vec<String> = cs.iter().map(|d| format!("  {}", d.display())).collect();
            format!(
                "error: the standard library was not found; looked in:\n{}\nhelp: set CHECKERS_STD to the directory holding prelude.ck",
                looked.join("\n")
            )
        })
    })
    .clone()
}

/// The text of standard-library module `name` (`std.collection.list`), read once.
pub fn source(name: &str) -> Option<String> {
    static TEXTS: OnceLock<Mutex<HashMap<String, Option<String>>>> = OnceLock::new();
    let rest = name.strip_prefix("std.")?;
    let texts = TEXTS.get_or_init(|| Mutex::new(HashMap::new()));
    let mut t = texts.lock().unwrap_or_else(|e| e.into_inner());
    t.entry(name.to_string())
        .or_insert_with(|| {
            let d = dir().ok()?;
            let rel: PathBuf = rest.split('.').collect::<PathBuf>().with_extension("ck");
            crate::overlay::read(&d.join(rel)).ok()
        })
        .clone()
}

/// Whether `path` is the file of standard-library module `name`.
pub fn is_std_file(name: &str, path: &std::path::Path) -> bool {
    let Some(rest) = name.strip_prefix("std.") else { return false };
    let Ok(d) = dir() else { return false };
    let own = d.join(rest.split('.').collect::<PathBuf>().with_extension("ck"));
    let same = |p: &std::path::Path| std::fs::canonicalize(p).unwrap_or_else(|_| crate::overlay::absolute(p));
    same(&own) == same(path)
}

/// The file `m` was read from, at `path`, isn't the standard library's, but
/// `m` names itself one of its modules: E0223, and `m` loses the name (its
/// file's is taken), since that module is another one (§6 rule 5).
pub fn not_std(path: &std::path::Path, m: &mut Module) -> Option<Diagnostic> {
    let named = m.name.take_if(|q| q.dotted().starts_with("std.") && !is_std_file(&q.dotted(), path))?;
    let name = named.dotted();
    let shown = crate::core::module_named(&name);
    let d = Diagnostic::error("E0223", text!("`{shown}` is a name of the standard library's, and this file isn't one of its modules"), named.span)
        .with_label(text!("modules named `std.…` are the standard library's"));
    // A file of another copy of the standard library.
    let up = name.split('.').count() - 1;
    let copy = path.ancestors().nth(up).is_some_and(|d| crate::overlay::is_file(&d.join("prelude.ck")));
    Some(if copy {
        // It is written as part of that library (`__builtin`, the types of
        // literals): what is wrong with it here follows from this.
        m.imports.clear();
        m.decls.clear();
        d.with_help(text!("to check another copy of the standard library, set `CHECKERS_STD` to its directory"))
    } else {
        d.with_help(text!("give the module another name, such as `{}`", crate::core::module_named(name.trim_start_matches("std."))))
    })
}

/// The standard-library modules exporting the value `name`: a function,
/// constant or lemma declared `export`, or a function of an exported
/// class. Read from the sources, for an unknown name's help.
pub fn exporters(name: &str) -> Vec<String> {
    let declares = |line: &str| {
        let mut words = line.split_whitespace().skip_while(|w| matches!(*w, "export" | "transparent" | "partial"));
        matches!(words.next(), Some("fn" | "let" | "lemma")) && words.next() == Some(name)
    };
    let mut out = Vec::new();
    for m in modules() {
        let Some(src) = source(&m) else { continue };
        let mut in_class = false;
        let found = src.lines().any(|l| {
            if !l.starts_with(' ') && !l.is_empty() {
                in_class = l.starts_with("export class ");
                return l.starts_with("export ") && declares(l);
            }
            in_class && l.starts_with("    fn ") && declares(l)
        });
        if found {
            out.push(m);
        }
    }
    out
}

/// Whether a module whose syntax tree is `m` gives another package
/// something to import (§6 rule 11): an `export` declaration, or an
/// instance whose class and types another package can name, each
/// declared `export` (in this module, or in another of its package) or in
/// another package. `sibling` gives another module of its package by the
/// path `m` imports it by, and `None` for another package's.
pub fn gives_others(m: &Module, sibling: &dyn Fn(&str) -> Option<Module>) -> bool {
    // A re-export to every importer (§6 rule 12).
    m.imports.iter().any(|i| matches!(i.reexport, Some((crate::syntax::ast::Reexport::Export, _))) && i.items.as_ref().is_some_and(|v| !v.is_empty()))
        || m.decls.iter().any(|d| match &d.kind {
        DeclKind::Instance { class, tys, .. } => {
            std::iter::once(class).chain(tys).all(|e| named_by_others(m, e, sibling))
        }
        _ => d.export != Export::No && !d.internal,
    })
}

/// Whether another package can name the class or the type constructor of
/// `e`, written in `m`: `C`, `q.C` through an import's qualifier, or `C`
/// applied to types. A name `m` neither declares nor imports by name is
/// another package's, which `m` imports by default (`std.prelude`'s, outside
/// `std`). A variable or a tuple names nothing to hide.
fn named_by_others(m: &Module, e: &Expr, sibling: &dyn Fn(&str) -> Option<Module>) -> bool {
    let mut h = e;
    while let ExprKind::App(f, _) = &h.kind {
        h = f;
    }
    let exported_in = |path: &str, name: &str| sibling(path).is_none_or(|other| declared(&other, name).is_none_or(|d| d.export != Export::No && !d.internal));
    match &h.kind {
        ExprKind::Con(n) => match declared(m, n) {
            Some(d) => d.export != Export::No && !d.internal,
            None => m
                .imports
                .iter()
                .find_map(|i| Some((i, i.items.iter().flatten().find(|x| x.local().name == *n)?)))
                .is_none_or(|(i, x)| exported_in(&i.path.dotted(), &x.name.name)),
        },
        ExprKind::Field(q, n) => match &q.kind {
            ExprKind::Var(q) => m
                .imports
                .iter()
                .find(|i| i.qualifier().is_some_and(|a| a.name == *q))
                .is_none_or(|i| exported_in(&i.path.dotted(), &n.name)),
            _ => true,
        },
        _ => true,
    }
}

/// The type or class `name` declares in `m`.
fn declared<'a>(m: &'a Module, name: &str) -> Option<&'a crate::syntax::ast::Decl> {
    m.decls.iter().find(|d| match &d.kind {
        DeclKind::Enum { name: n, .. } | DeclKind::Record { name: n, .. } | DeclKind::Alias { name: n, .. } | DeclKind::Class { name: n, .. } => n.name == name,
        _ => false,
    })
}

/// Another standard-library module, as a module of `std` imports it
/// (`std.collection.list`), for [`gives_others`].
pub fn std_sibling(path: &str) -> Option<Module> {
    std_sibling_text(path).map(|s| s.1)
}

/// Another standard-library module and its text, for `ckc doc`.
pub fn std_sibling_text(path: &str) -> Option<(String, Module)> {
    source(path).map(|text| {
        let m = crate::syntax::parse_module(&text).0;
        (text.to_string(), m)
    })
}

/// The standard-library modules listed to a module of package `pkg`
/// (§6 rule 11): every one within `std`; elsewhere those that give
/// another package something.
pub fn modules_for(pkg: &str) -> Vec<String> {
    let all = modules();
    if pkg == "std" {
        return all;
    }
    all.into_iter().filter(|m| std_sibling(m).is_some_and(|module| gives_others(&module, &std_sibling))).collect()
}

/// The standard-library modules named `last` wherever they sit
/// (`list` is `std.collection.list`, `string` is `std.string`) that
/// package `pkg` can import (§6 rule 11), the shortest path first.
pub fn modules_named(last: &str, pkg: &str) -> Vec<String> {
    let mut ms: Vec<String> = modules()
        .into_iter()
        .filter(|m| m.rsplit('.').next() == Some(last))
        .filter(|m| pkg == "std" || std_sibling(m).is_some_and(|module| gives_others(&module, &std_sibling)))
        .collect();
    ms.sort_by_key(|m| m.matches('.').count());
    ms
}

/// Every standard-library module, sorted by name.
pub fn modules() -> Vec<String> {
    fn walk(base: &std::path::Path, d: &std::path::Path, out: &mut Vec<String>) {
        for (name, is_dir) in crate::overlay::list_dir(d) {
            let p = d.join(name);
            if is_dir {
                walk(base, &p, out);
            } else if p.extension().is_some_and(|x| x == "ck") {
                if let Ok(rel) = p.strip_prefix(base) {
                    let name: Vec<String> = rel.with_extension("").iter().map(|c| c.to_string_lossy().to_string()).collect();
                    out.push(format!("std.{}", name.join(".")));
                }
            }
        }
    }
    let mut out = Vec::new();
    if let Ok(d) = dir() {
        walk(&d, &d, &mut out);
    }
    out.sort();
    out
}

impl Elab {
    /// Load a stdlib module if it isn't loaded yet. Returns false if it doesn't exist.
    pub fn load_stdlib(&mut self, name: &str) -> bool {
        if self.modules.contains_key(name) {
            return true;
        }
        let Some(text) = source(name) else { return false };
        let rel = name.trim_start_matches("std.").replace('.', "/");
        let file = SourceFile::new(format!("<std>/{rel}.ck"), text.clone());
        if let Ok(d) = dir() {
            self.paths.insert(name.to_string(), crate::overlay::absolute(&d.join(format!("{rel}.ck"))));
        }
        let (m, diags) = crate::syntax::parse_module(&text);
        for d in diags {
            self.diags.push((name.to_string(), d));
        }
        self.sources.insert(name.to_string(), file);
        self.require_declared(name, name, &m);
        let saved = std::mem::take(&mut self.cur);
        let saved_fn = self.cur_fn.take();
        let saved_calls = std::mem::take(&mut self.calls);
        let saved_mod_fns = std::mem::take(&mut self.module_fns);
        let saved_deferred = std::mem::take(&mut self.deferred);
        self.elab_module(name, &m, true);
        self.cur = saved;
        self.cur_fn = saved_fn;
        self.calls = saved_calls;
        self.module_fns = saved_mod_fns;
        self.deferred = saved_deferred;
        true
    }

    /// E0223 unless the file of module `key` declares `module name`.
    fn require_declared(&mut self, key: &str, name: &str, m: &crate::syntax::ast::Module) {
        match &m.name {
            Some(q) if q.dotted() == name => {}
            other => {
                let shown = crate::core::module_named(name);
                let span = other.as_ref().map(|q| q.span).unwrap_or_default();
                let found = other.as_ref().map(|q| q.dotted()).unwrap_or_default();
                let why = if key == name {
                    text!("because it is imported as `{shown}`")
                } else {
                    let pkg = key.strip_suffix(name).unwrap_or(key).trim_end_matches('.');
                    text!("its path in package `{}`", crate::core::module_named(pkg))
                };
                self.diags.push((
                    key.to_string(),
                    Diagnostic::error("E0223", text!("this file must declare `module {shown}`, {why}"), span)
                        .with_label(if found.is_empty() { text!("no module declaration") } else { text!("declares `{}`", crate::core::module_named(&found)) })
                        .with_help(text!("start the file with `module {shown}`")),
                ));
            }
        }
    }

    /// Load the program module `a.b` from `a/b.ck` beside the program (#548).
    /// Returns false if there is no such file.
    pub fn load_user(&mut self, name: &str, _span: crate::source::Span) -> bool {
        let Some(base) = self.base_dir.clone() else { return false };
        self.load_file(name, name, &base, None)
    }

    /// Load module `rel` of dependency `pkg` (#608): the file `rel`'s path
    /// in the package's directory, known as `pkg.rel`.
    pub fn load_package(&mut self, pkg: &str, rel: &str) -> bool {
        let Some(base) = packages().dirs.get(pkg).cloned() else { return false };
        self.load_file(&format!("{pkg}.{rel}"), rel, &base, Some(pkg))
    }

    /// Load the module known as `key`, declared `module declared`, from
    /// `declared`'s path under `base`.
    fn load_file(&mut self, key: &str, declared: &str, base: &std::path::Path, pkg: Option<&str>) -> bool {
        let rel: PathBuf = declared.split('.').collect::<PathBuf>().with_extension("ck");
        let path = base.join(&rel);
        let Ok(text) = crate::overlay::read(&path) else { return false };
        self.paths.insert(key.to_string(), crate::overlay::absolute(&path));
        let shown = match pkg {
            Some(p) => format!("<{p}>/{}", rel.to_string_lossy()),
            None => path.to_string_lossy().to_string(),
        };
        let file = SourceFile::new(shown, text.clone());
        let (m, diags) = crate::syntax::parse_module(&text);
        let broken = diags.iter().any(|d| d.is_error());
        for d in diags {
            self.diags.push((key.to_string(), d));
        }
        for d in crate::lint::naming(&m) {
            self.diags.push((key.to_string(), d));
        }
        self.sources.insert(key.to_string(), file);
        self.user_modules.push(key.to_string());
        if let Some(p) = pkg {
            self.module_pkg.insert(key.to_string(), p.to_string());
        }
        if broken {
            // Its errors are reported; importers see an empty module.
            self.modules.insert(key.to_string(), super::ModuleInfo { name: key.to_string(), broken: true, ..Default::default() });
            return true;
        }
        self.require_declared(key, declared, &m);
        let saved = std::mem::take(&mut self.cur);
        let saved_fn = self.cur_fn.take();
        let saved_calls = std::mem::take(&mut self.calls);
        let saved_mod_fns = std::mem::take(&mut self.module_fns);
        let saved_deferred = std::mem::take(&mut self.deferred);
        self.elab_module(key, &m, false);
        self.cur = saved;
        self.cur_fn = saved_fn;
        self.calls = saved_calls;
        self.module_fns = saved_mod_fns;
        self.deferred = saved_deferred;
        true
    }

    pub fn stdlib_error(&mut self, name: &str, d: Diagnostic) {
        self.diags.push((name.to_string(), d));
    }
}

/// The program's modules under `root` (#548): every `.ck` file whose path
/// is a module's name (`a/b.ck` is `a.b`), by path; none under a hidden
/// directory or `target` (`overlay::list_sources`). What `ckc index` takes
/// for a package. An empty `root` is the current directory.
pub fn package_modules(root: &std::path::Path) -> Vec<String> {
    fn walk(base: &std::path::Path, dir: &std::path::Path, out: &mut Vec<String>) {
        for (name, is_dir) in crate::overlay::list_sources(dir) {
            let p = dir.join(&name);
            if is_dir {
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
    let root = if root.as_os_str().is_empty() { std::path::Path::new(".") } else { root };
    let mut out = Vec::new();
    walk(root, root, &mut out);
    out
}

/// The modules a module's text imports, read from its `import` lines
/// alone: the text before its first declaration, which is a line at the
/// left margin, outside parentheses, that is neither its `module` line nor
/// an `import` (§9.2: imports come first).
pub fn imports_of(text: &str) -> Vec<String> {
    let mut depth = 0i32;
    let mut end = text.len();
    let mut at = 0;
    for line in text.split_inclusive('\n') {
        let code = line.split('#').next().unwrap_or("");
        if depth == 0 && code.starts_with(|c: char| c.is_ascii_alphabetic()) {
            let mut words = code.split_whitespace();
            let first = words.next().unwrap_or("");
            let import = match first {
                "module" | "import" => true,
                "export" | "internal" => words.next() == Some("import"),
                _ => false,
            };
            if !import {
                end = at;
                break;
            }
        }
        depth += code.matches('(').count() as i32 - code.matches(')').count() as i32;
        at += line.len();
    }
    let (m, _) = crate::syntax::parse_module(&text[..end]);
    m.imports.iter().map(|i| i.path.dotted()).collect()
}

/// What the modules of package `pkg` (`std`, or the program's, `.`, under
/// `base`) other than those `loaded` import from `targets`, modules of that
/// package: for each target one of them imports, the names those modules
/// can use of it, as their text says (§9.7).
pub fn used_elsewhere(pkg: &str, base: Option<&std::path::Path>, targets: &HashSet<&str>, loaded: &[String]) -> HashMap<String, HashSet<String>> {
    let modules = match (pkg, base) {
        ("std", _) => modules(),
        (".", Some(b)) => package_modules(b),
        _ => Vec::new(),
    };
    let mut out: HashMap<String, HashSet<String>> = HashMap::new();
    for m in modules {
        if loaded.contains(&m) {
            continue;
        }
        let text = if pkg == "std" {
            source(&m)
        } else {
            base.and_then(|b| crate::overlay::read(&b.join(m.split('.').collect::<PathBuf>().with_extension("ck"))).ok())
        };
        let text = text.unwrap_or_default();
        for i in every_import(&text) {
            let path = i.path.dotted();
            if !targets.contains(path.as_str()) {
                continue;
            }
            let names = out.entry(path).or_default();
            names.extend(i.items.iter().flatten().map(|x| x.name.name.clone()));
            if let Some(q) = i.qualifier() {
                names.extend(after_qualifier(&text, &q.name));
            }
        }
    }
    out
}

/// Every import written in `text`: a module's own, and those of the code
/// in its doc comments. A line that only looks like one may be among them.
fn every_import(text: &str) -> Vec<crate::syntax::ast::Import> {
    let mut out = Vec::new();
    // A comment's code, and its lines that aren't shown (`#!`).
    let mut lines = text.lines().map(|l| {
        let mut l = l.trim_start();
        for mark in ["#", "#!"] {
            l = l.strip_prefix(mark).unwrap_or(l).trim_start();
        }
        l
    });
    while let Some(l) = lines.next() {
        if !["import ", "export import ", "internal import "].iter().any(|k| l.starts_with(k)) {
            continue;
        }
        let code = |l: &str| l.split('#').next().unwrap_or("").to_string();
        let mut import = code(l);
        while import.matches('(').count() > import.matches(')').count() {
            let Some(l) = lines.next() else { break };
            import.push(' ');
            import.push_str(&code(l));
        }
        import.push('\n');
        out.extend(crate::syntax::parse_module(&import).0.imports.read);
    }
    out
}

/// The names written after `q.` anywhere in `text`: in code, in a
/// template's holes, and in comments, whose links and code name
/// declarations too.
fn after_qualifier(text: &str, q: &str) -> Vec<String> {
    let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    text.match_indices(&format!("{q}."))
        .filter(|(at, _)| !text[..*at].ends_with(ident))
        .map(|(at, x)| text[at + x.len()..].chars().take_while(|c| ident(*c)).collect::<String>())
        .filter(|n| !n.is_empty())
        .collect()
}

/// Does standard-library module `from` import module `to`, directly or
/// through the modules it imports, as their sources say? (Whether `to` can
/// import `from` without a cycle, whether or not either is loaded.)
pub fn imports(from: &str, to: &str) -> bool {
    let mut seen: HashSet<String> = HashSet::from([from.to_string()]);
    let mut todo = vec![from.to_string()];
    while let Some(m) = todo.pop() {
        let Some(text) = source(&m) else { continue };
        let (module, _) = crate::syntax::parse_module(&text);
        for imp in &module.imports {
            let path = imp.path.dotted();
            if path == to {
                return true;
            }
            if path.starts_with("std.") && seen.insert(path.clone()) {
                todo.push(path);
            }
        }
    }
    false
}
