//! The prover pipeline (SPEC §7, M3): obligations → SMT-LIB → Z3 → diagnostics.

pub mod free;
pub mod smt;
mod grow;

use crate::core::{local_named, module_named, verbatim, wording, Joined, Lit, Scope, Text, Tm};
use std::rc::Rc;
use crate::diag::Diagnostic;
use crate::core::article;
use crate::elab::{Elab, ObKind, Obligation, Probe, ProbeKind, Vacuity, VacuityKind, WeakenRole};
use crate::source::Span;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use smt::Sort;

#[derive(Clone)]
pub struct Verified {
    pub diags: Vec<Diagnostic>,
    pub proved: usize,
    /// Z3 answers asked for, and how many came from the cache (#591).
    pub asked: usize,
    pub reused: usize,
}

enum Answer {
    Unsat,
    Sat(String),
    Unknown(String),
}

/// Z3 reports API misuse through an error handler; the default one may exit
/// the process. SMT-LIB errors come back in the output text instead.
unsafe extern "C" fn ignore_error(_: z3_sys::Z3_context, _: z3_sys::Z3_error_code) {}

/// The linked-in Z3's version (#542): the release, the same for every build
/// of it (some builds' full version names a commit too).
pub fn z3_version() -> Option<String> {
    let (mut major, mut minor, mut build, mut rev) = (0, 0, 0, 0);
    // SAFETY: writes four integers.
    unsafe { z3_sys::Z3_get_version(&mut major, &mut minor, &mut build, &mut rev) };
    Some(format!("Z3 {major}.{minor}.{build}.{rev}"))
}

/// Z3's work limit per query (#602): unlike a timeout, it gives the same
/// answer on every machine and at any load. Twice the work the hardest
/// answer in the repository needs (a counterexample in `tests/run/echo.ck`,
/// 3 050 000, 11/10/2026); the hardest proof needs 154 000.
pub const RLIMIT: u64 = 6_000_000;

/// The work limit for the weaker queries tried first (§7.2): a shortcut,
/// so giving up on one only costs this much before the next. 1.5 times the
/// hardest proof they give in the repository (660 000; the next is 255 000).
pub const QUICK_RLIMIT: u64 = 1_000_000;
/// For asking whether a branch can run (#633 d): a contradiction among the
/// facts is found quickly or not at all, and there is one query per branch.
pub const PROBE_RLIMIT: u64 = 200_000;

/// For asking whether a declaration's conditions can all hold (E0457): 2.8
/// times the most any answer needs in the repository (7 180, a `sat`, of
/// 3 528 queries, 25/11/2026); a contradiction among a few conditions
/// needs far less (under 200). One query per declaration, so a query Z3
/// gives up on (77 of them, reported as nothing) mustn't cost much.
pub const VACUITY_RLIMIT: u64 = 20_000;

/// The work limit each query is tried with first (#639): nearly every
/// answer in the repository needs far less (all but 0.2%), and a query that
/// can't prove its goal often searches until its limit, so giving up costs
/// this before the next query.
pub const FIRST_RLIMIT: u64 = 200_000;

/// A weaker query, tried first: with the smaller work limit.
fn quick(q: Option<String>) -> Option<String> {
    q.map(|t| with_limit(&t, QUICK_RLIMIT))
}

/// The option that sets a query's work limit: Z3 keeps this one in the
/// query's own context. `:rlimit` and `:timeout` are parameters of the whole
/// process, which every context copies when any is set: a query would run
/// with the limit of one solved at the same time on another thread.
const LIMIT_OPTION: &str = "(set-option :reproducible-resource-limit ";

fn limit_option(limit: u64) -> String {
    format!("{LIMIT_OPTION}{limit})")
}

/// The options every query starts with: the safety cap, the same for all,
/// then its work limit (setting the cap copies the process's limit, none).
pub(crate) fn options(limit: u64) -> String {
    format!("(set-option :produce-models true)\n(set-option :timeout {SAFETY_MS})\n{}\n", limit_option(limit))
}

/// A query made with the work limit `from`, with the limit `to`.
fn relimit(t: &str, from: u64, to: u64) -> String {
    t.replacen(&limit_option(from), &limit_option(to), 1)
}

/// A query with another work limit.
fn with_limit(t: &str, limit: u64) -> String {
    relimit(t, RLIMIT, limit)
}

/// A wall-clock cap, in case Z3 is slow to use up its work limit. An answer
/// it cuts off depends on the machine, so it isn't cached.
pub const SAFETY_MS: u64 = 60_000;

/// Where Z3's answers are cached (#591), if anywhere.
static CACHE: std::sync::Mutex<Option<std::path::PathBuf>> = std::sync::Mutex::new(None);
static ASKED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static REUSED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
/// Queries Z3 rejected (a checkers bug, §7.3), in this process.
static REJECTED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// How many of the answers asked for in this process came from the cache
/// (#591), and how many were asked for: in the proofs phase, and for
/// modules proved while the program was loaded (§8.9).
pub fn answers() -> (usize, usize) {
    (REUSED.load(std::sync::atomic::Ordering::Relaxed), ASKED.load(std::sync::atomic::Ordering::Relaxed))
}

/// How many queries Z3 has rejected in this process: always 0 unless
/// checkers has a bug (§7.3).
pub fn rejected() -> usize {
    REJECTED.load(std::sync::atomic::Ordering::Relaxed)
}

/// Z3's error if it rejected the query: an `(error …)` before its answer.
/// (After it, an error only says there is no model or unsat core to give.)
fn rejection(out: &str) -> Option<&str> {
    out.lines().take_while(|l| !matches!(l.trim(), "sat" | "unsat" | "unknown" | "timeout")).find(|l| l.starts_with("(error"))
}

/// Cache Z3's answers in `dir` (`None`: don't).
pub fn set_cache(dir: Option<std::path::PathBuf>) {
    *CACHE.lock().unwrap_or_else(|e| e.into_inner()) = dir;
}

pub(crate) fn cache_dir() -> Option<std::path::PathBuf> {
    CACHE.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

/// Where the standard library's verified modules, and Z3's answers to its
/// queries, are cached, if anywhere: `CHECKERS_STD_CACHE`, which `--no-cache`
/// leaves on. The golden tests prove the standard library once for all their
/// `ckc` processes there, each case's own modules still proved from scratch.
static STD_CACHE: std::sync::Mutex<Option<std::path::PathBuf>> = std::sync::Mutex::new(None);

/// Cache the standard library's verified modules and Z3's answers to its
/// queries in `dir` (`None`: where everything else is).
pub fn set_std_cache(dir: Option<std::path::PathBuf>) {
    *STD_CACHE.lock().unwrap_or_else(|e| e.into_inner()) = dir;
}

fn std_cache_dir() -> Option<std::path::PathBuf> {
    STD_CACHE.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

std::thread_local! {
    /// Whether the queries this thread asks now are a standard-library
    /// module's: set while one is proved, and in the workers solving them.
    static PROVING_STD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// While it lives, this thread's queries are module `m`'s.
struct Proving(bool);

impl Proving {
    fn module(m: &str) -> Proving {
        Proving(PROVING_STD.replace(is_std(m)))
    }
}

impl Drop for Proving {
    fn drop(&mut self) {
        PROVING_STD.set(self.0);
    }
}

/// A module of the package `std`.
fn is_std(m: &str) -> bool {
    m.starts_with("std.")
}

/// The cache of the module `std` says (a standard-library module's, or
/// another's), if any.
fn cache_for(std: bool) -> Option<std::path::PathBuf> {
    if std {
        if let Some(d) = std_cache_dir() {
            return Some(d);
        }
    }
    cache_dir()
}

// ── Verified modules (#628) ─────────────────────────────────────────────────

/// What a module verified before contributes: how many obligations it
/// proved, and its warnings.
#[derive(Clone)]
pub struct Remembered {
    pub proved: usize,
    /// Its proofs phase's warnings (W022, #633).
    pub warnings: Vec<Diagnostic>,
}

/// Where verified modules are remembered, if anywhere: beside Z3's answers,
/// unless the prover is being watched.
pub fn modules_dir() -> Option<std::path::PathBuf> {
    modules_dir_for(false)
}

/// Whether any module is remembered: the standard library's, or others.
pub fn remembers_modules() -> bool {
    modules_dir_for(false).is_some() || modules_dir_for(true).is_some()
}

/// Where module `m` is remembered, if anywhere: a standard-library module
/// beside the standard library's answers (`set_std_cache`).
fn modules_dir_of(m: &str) -> Option<std::path::PathBuf> {
    modules_dir_for(is_std(m))
}

fn modules_dir_for(std: bool) -> Option<std::path::PathBuf> {
    if std::env::var_os("CHECKERS_SMT_DUMP").is_some() || std::env::var_os("CHECKERS_SMT_TIME").is_some() {
        return None;
    }
    cache_for(std).map(|d| d.join("modules"))
}

const MODULE_HEADER: &str = "checkers module 6";

/// A module's key (`module_keys`), in two forms, each standing for
/// exactly what the module's proofs and closed lemmas can depend on.
#[derive(Clone, Debug)]
pub struct ModuleKey {
    /// In this process: each text it covers by its number (`text_number`).
    process: String,
    /// Its name in `modules/`, if it has one: the name of the key's text,
    /// each text in it named in turn, all kept in `modules/texts/` and
    /// compared (`kept_name`). None where nothing is remembered, or where a
    /// different text is kept under one of those digests.
    disk: Option<String>,
}

/// Modules this process has verified, by their keys' `process` form: a doc
/// comment's code block imports the module it is in, and the standard
/// library, all just verified (#642 k).
static VERIFIED: std::sync::Mutex<Option<std::collections::HashMap<String, Remembered>>> = std::sync::Mutex::new(None);

/// Module `m`, verified under `key` before, by this process or (beside
/// Z3's answers) an earlier one, if it was.
pub fn recall(m: &str, key: &ModuleKey) -> Option<Remembered> {
    let memo = VERIFIED.lock().unwrap_or_else(|p| p.into_inner()).as_ref().and_then(|x| x.get(&key.process).cloned());
    if memo.is_some() {
        return memo;
    }
    remembered(m, key.disk.as_deref()?)
}

/// The number of `text` in this process: texts get the same number exactly
/// when they are equal (a hash only finds the text to compare).
fn text_number(text: &str) -> usize {
    static TEXTS: std::sync::Mutex<Option<std::collections::HashMap<String, usize>>> = std::sync::Mutex::new(None);
    let mut texts = TEXTS.lock().unwrap_or_else(|p| p.into_inner());
    let texts = texts.get_or_insert_with(Default::default);
    if let Some(n) = texts.get(text) {
        return *n;
    }
    let n = texts.len();
    texts.insert(text.to_string(), n);
    n
}

/// The name `text` goes by in `dir`: its digest, if the text kept under
/// that digest there is `text` (kept there now if none is), and None if a
/// different text is, or it can't be kept. A text is kept once and never
/// replaced, so two different texts never go by one name, in this process
/// or another, whatever their digests.
pub(crate) fn kept_name(dir: &std::path::Path, text: &[u8]) -> Option<String> {
    let d = digest_bytes(text);
    let path = dir.join(&d);
    let same = |path: &std::path::Path| std::fs::read(path).is_ok_and(|kept| kept == text);
    if same(&path) {
        return Some(d);
    }
    // Kept whole or not at all, and never over another text: written
    // elsewhere, then linked to its name, which fails if it has one.
    std::fs::create_dir_all(dir).ok()?;
    let tmp = dir.join(format!("{d}.{}", crate::known_cache::unique()));
    std::fs::write(&tmp, text).ok()?;
    let linked = std::fs::hard_link(&tmp, &path);
    let _ = std::fs::remove_file(&tmp);
    // Linked, or kept meanwhile by another process: the same text?
    (linked.is_ok() || same(&path)).then_some(d)
}

/// Each module's key (#628): its name and text, the text of every program
/// or dependency module it depends on, directly or through others (the
/// modules it imports and those of the instances its checking chose, #272),
/// the standard library's text (all of it: its modules give one another, and
/// every module, the well-known types), the Z3 release and the `ckc`
/// executable. None for a module without its text, or depending on one, and
/// for one that is being loaded or depends on one that is: what it depends
/// on isn't all known yet. Computed again whenever what they stand for may
/// have changed (`Elab::deps_version`): a key read while checking is kept
/// only while no module is loaded or begun or finished, and no dependency
/// recorded, since.
pub fn module_keys(e: &Elab) -> crate::elab::ModuleKeys {
    let now = e.deps_version();
    if let Some((at, keys)) = &*e.module_keys.borrow() {
        if *at == now {
            return keys.clone();
        }
    }
    let keys = std::rc::Rc::new(compute_module_keys(e));
    *e.module_keys.borrow_mut() = Some((now, keys.clone()));
    keys
}

/// The standard library's part of a key on disk: each of its modules,
/// loaded or not, with the name of its text in `dir` (`kept_name`), as
/// read once in this process (`stdlib::source`). Every module, so that a
/// key formed while the program is still being loaded, for a module proved
/// then (§8.9), is the one formed once it is, which the module was
/// remembered under. Found once per directory; a key in this process
/// needn't stand for it, as it is always the same here.
fn std_part(dir: &std::path::Path) -> Option<String> {
    static MODULES: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();
    static PARTS: std::sync::Mutex<Option<std::collections::HashMap<std::path::PathBuf, Option<String>>>> = std::sync::Mutex::new(None);
    let mut parts = PARTS.lock().unwrap_or_else(|p| p.into_inner());
    let part = parts.get_or_insert_with(Default::default).entry(dir.to_path_buf()).or_insert_with(|| {
        let mut part = String::new();
        for m in MODULES.get_or_init(crate::elab::stdlib::modules) {
            let text = crate::elab::stdlib::source(m)?;
            part += &format!("std {m} {}\n", kept_name(dir, text.as_bytes())?);
        }
        Some(part)
    });
    part.clone()
}

fn compute_module_keys(e: &Elab) -> std::collections::HashMap<String, ModuleKey> {
    use std::collections::BTreeSet;
    use std::collections::HashMap;
    let tool = format!("{} z3 {}", tool_identity(), z3_version().unwrap_or_default());
    // Where the texts of the standard library's keys are kept, and the others'.
    let dirs = [false, true].map(|std| modules_dir_for(std).map(|d| d.join("texts")));
    // Each text's name in each, found once, by the module it is the text
    // of.
    let mut names: HashMap<(bool, String), Option<String>> = HashMap::new();
    let mut name = |std: bool, m: &str, text: &str| -> Option<String> {
        let dir = dirs[std as usize].as_ref()?;
        names.entry((std, m.to_string())).or_insert_with(|| kept_name(dir, text.as_bytes())).clone()
    };
    let edges = |m: &str| e.deps_of(m).filter(|d| !is_std(d)).cloned().collect::<Vec<String>>();
    let mut keys = HashMap::new();
    'modules: for m in e.modules.keys() {
        let Some(text) = e.sources.get(m) else { continue };
        if e.is_loading(m) {
            continue;
        }
        let std = is_std(m);
        // Everything it depends on; a cycle through instances is fine.
        let mut seen = BTreeSet::new();
        let mut todo = edges(m);
        while let Some(d) = todo.pop() {
            if d != *m && seen.insert(d.clone()) {
                todo.extend(edges(&d));
            }
        }
        // Each text by its number here, and by its kept name on disk.
        let mut process = format!("{tool}\nmodule {m} {}\n", text_number(&text.text));
        let mut disk = (|| Some(format!("{MODULE_HEADER}\n{tool}\n{}module {m} {}\n", std_part(dirs[std as usize].as_ref()?)?, name(std, m, &text.text)?)))();
        for d in &seen {
            let Some(f) = e.sources.get(d) else { continue 'modules };
            if e.is_loading(d) {
                continue 'modules;
            }
            process += &format!("uses {d} {}\n", text_number(&f.text));
            disk = disk.and_then(|k| Some(format!("{k}uses {d} {}\n", name(std, d, &f.text)?)));
        }
        let disk = disk.and_then(|k| kept_name(dirs[std as usize].as_ref()?, k.as_bytes()));
        keys.insert(m.clone(), ModuleKey { process, disk });
    }
    keys
}

/// Module `m`, verified under the key named `key` on disk, if it was.
fn remembered(m: &str, key: &str) -> Option<Remembered> {
    let text = std::fs::read_to_string(modules_dir_of(m)?.join(key)).ok()?;
    let mut lines = text.lines();
    if lines.next()? != MODULE_HEADER {
        return None;
    }
    let proved = lines.next()?.strip_prefix("proved ")?.parse().ok()?;
    let warnings = lines.map(|l| unflatten(l.strip_prefix("warning ")?)).collect::<Option<Vec<_>>>()?;
    Some(Remembered { proved, warnings })
}

/// A warning on one line: `CODE START END` and its texts, separated by
/// U+001F, newlines escaped.
fn flatten(d: &Diagnostic) -> String {
    let esc = |t: &str| t.replace('\\', "\\\\").replace('\n', "\\n").replace('\u{1f}', " ");
    let mut parts = vec![esc(&d.message), esc(d.label.as_deref().unwrap_or("")), esc(d.help.as_deref().unwrap_or(""))];
    parts.extend(d.notes.iter().map(|n| esc(n)));
    format!("{} {} {} {}", d.code, d.span.start, d.span.end, parts.join("\u{1f}"))
}

fn unflatten(line: &str) -> Option<Diagnostic> {
    let mut it = line.splitn(4, ' ');
    let code = match it.next()? {
        "W022" => "W022",
        _ => return None,
    };
    let start = it.next()?.parse().ok()?;
    let end = it.next()?.parse().ok()?;
    let unesc = |t: &str| {
        let mut out = String::new();
        let mut cs = t.chars();
        while let Some(c) = cs.next() {
            match (c, c == '\\') {
                (_, true) => match cs.next() {
                    Some('n') => out.push('\n'),
                    Some(x) => out.push(x),
                    None => {}
                },
                (c, false) => out.push(c),
            }
        }
        out
    };
    let parts: Vec<Text> = it.next()?.split('\u{1f}').map(|t| Text::filed(unesc(t))).collect();
    let mut d = Diagnostic::warning(code, parts.first()?.clone(), Span { start, end });
    if let Some(l) = parts.get(1).filter(|l| !l.is_empty()) {
        d = d.with_label(l.clone());
    }
    if let Some(h) = parts.get(2).filter(|h| !h.is_empty()) {
        d = d.with_help(h.clone());
    }
    for n in parts.iter().skip(3) {
        d = d.with_note(n.clone());
    }
    Some(d)
}

/// Remember that module `m`, under `key`, verified with `v`: in this
/// process, and on disk where its key has a name there.
pub fn remember(m: &str, key: &ModuleKey, v: &Verified) {
    let r = Remembered { proved: v.proved, warnings: v.diags.iter().filter(|d| d.code == "W022").cloned().collect() };
    VERIFIED.lock().unwrap_or_else(|p| p.into_inner()).get_or_insert_with(Default::default).insert(key.process.clone(), r);
    let (Some(dir), Some(key)) = (modules_dir_of(m), &key.disk) else { return };
    if std::fs::create_dir_all(&dir).is_err() {
        return;
    }
    let mut out = format!("{MODULE_HEADER}\nproved {}\n", v.proved);
    for d in v.diags.iter().filter(|d| d.code == "W022") {
        out += &format!("warning {}\n", flatten(d));
    }
    // Written whole, then renamed: a reader never sees half of it.
    let tmp = dir.join(format!("{key}.{}", std::process::id()));
    if std::fs::write(&tmp, out).is_ok() {
        let _ = std::fs::rename(&tmp, dir.join(key));
    }
}

/// The `ckc` that computes: its version and executable (its size and
/// time), which a cached result depends on.
pub fn tool_identity() -> String {
    let exe = std::env::current_exe()
        .and_then(std::fs::metadata)
        .map(|m| format!("{} {:?}", m.len(), m.modified().ok()))
        .unwrap_or_default();
    format!("ckc {} {exe}", env!("CARGO_PKG_VERSION"))
}

/// A 128-bit digest, as hex: two different 64-bit hashes of `s`.
pub fn digest(s: &str) -> String {
    format!("{:032x}", digest128(s))
}

/// `digest`, as a number.
fn digest128(s: &str) -> u128 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    s.hash(&mut h);
    (fnv(s) as u128) << 64 | h.finish() as u128
}

/// `digest` of bytes.
pub fn digest_bytes(b: &[u8]) -> String {
    use std::hash::Hasher;
    let mut h = std::collections::hash_map::DefaultHasher::new();
    h.write(b);
    let mut f: u64 = 0xcbf29ce484222325;
    for x in b {
        f ^= *x as u64;
        f = f.wrapping_mul(0x100000001b3);
    }
    format!("{f:016x}{:016x}", h.finish())
}

/// A cache entry: a header with Z3's version and the query's length, the
/// query in full (compared on a hit, so a hash collision can't reuse a wrong
/// answer), then Z3's output.
fn cache_path(dir: &std::path::Path, version: &str, query: &str) -> std::path::PathBuf {
    dir.join("z3").join(format!("{:016x}", fnv(&format!("{version}\n{query}"))))
}

fn cached(query: &str) -> Option<String> {
    let dir = cache_for(PROVING_STD.get())?;
    let version = z3_version()?;
    let data = std::fs::read_to_string(cache_path(&dir, &version, query)).ok()?;
    let (header, rest) = data.split_once('\n')?;
    let (v, n) = header.strip_prefix("checkers z3 cache 1 ")?.rsplit_once(' ')?;
    let n: usize = n.parse().ok()?;
    (v == version && rest.get(..n)? == query).then(|| rest[n..].to_string())
}

fn store(query: &str, out: &str) {
    let (Some(dir), Some(version)) = (cache_for(PROVING_STD.get()), z3_version()) else { return };
    let path = cache_path(&dir, &version, query);
    let Some(parent) = path.parent() else { return };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }
    // Whole or not at all: write elsewhere, then rename.
    let tmp = path.with_extension(format!("tmp{}", std::process::id()));
    let data = format!("checkers z3 cache 1 {version} {}\n{query}{out}", query.len());
    if std::fs::write(&tmp, data).is_ok() {
        let _ = std::fs::rename(&tmp, &path);
    }
}

/// Z3's answer to one SMT-LIB script, from the cache or a fresh Z3 context.
fn ask(query: &str) -> Answer {
    answer(ask_out(query))
}

/// Z3's answers in this process, by query. A query is kept as the numbers
/// of its lines, each distinct line kept once and numbered in the order
/// first seen: two queries have the same numbers exactly when their texts
/// are the same, so an answer is found by the whole text (a hash only
/// picks where to look), at a few bytes a line for the lines queries share.
#[derive(Default)]
struct Memo {
    lines: HashMap<Box<str>, u32>,
    answers: HashMap<(Box<[u32]>, bool), String>,
}

impl Memo {
    /// `query` as the numbers of its lines, and whether it ends with a
    /// newline (which `split_terminator` drops); `None` if it has a line
    /// no query kept has.
    fn find(&self, query: &str) -> Option<(Box<[u32]>, bool)> {
        let lines = query.split_terminator('\n').map(|l| self.lines.get(l).copied()).collect::<Option<_>>()?;
        Some((lines, query.ends_with('\n')))
    }

    /// The answer kept for `query`, if any.
    fn answer(&self, query: &str) -> Option<String> {
        self.answers.get(&self.find(query)?).cloned()
    }

    /// Keep `out` as the answer to `query`, numbering its new lines.
    fn keep(&mut self, query: &str, out: &str) {
        let lines = query
            .split_terminator('\n')
            .map(|l| match self.lines.get(l) {
                Some(&n) => n,
                None => {
                    let n = self.lines.len() as u32;
                    self.lines.insert(l.into(), n);
                    n
                }
            })
            .collect();
        self.answers.insert((lines, query.ends_with('\n')), out.to_string());
    }
}

/// Z3's output for one SMT-LIB script, from the cache or a fresh Z3 context.
fn ask_out(query: &str) -> String {
    ASKED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    // The same query asked twice in this process: Z3's answer depends only
    // on the text, so it is reused (#639), found by the whole text. Each
    // query is kept as its lines, each distinct line once (`Memo`): the
    // queries of a module share most of their lines, and their texts in
    // full would take far more memory than the answers (#768).
    static MEMO: std::sync::Mutex<Option<Memo>> = std::sync::Mutex::new(None);
    let memo = |out: &str| {
        MEMO.lock().unwrap_or_else(|e| e.into_inner()).get_or_insert_with(Default::default).keep(query, out);
    };
    if let Some(out) = MEMO.lock().unwrap_or_else(|e| e.into_inner()).as_ref().and_then(|m| m.answer(query)) {
        REUSED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return out;
    }
    let out = match cached(query) {
        Some(out) => {
            REUSED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            out
        }
        None => {
            let start = std::time::Instant::now();
            let timed = std::env::var_os("CHECKERS_SMT_TIME").is_some();
            // Timed, Z3's statistics follow its output, for the work it used;
            // they are cut off before the output is read or stored.
            let mut out = if timed { run_z3(&format!("{query}(get-info :all-statistics)\n")) } else { run_z3(query) };
            let mut used = String::from("?");
            if timed {
                if let Some(at) = out.rfind("(:") {
                    used = out[at..].split(":rlimit-count").nth(1).and_then(|r| r.split_whitespace().next()).unwrap_or("?").trim_end_matches(')').to_string();
                    out.truncate(at);
                }
            }
            // `CHECKERS_SMT_TIME=1`: each query Z3 answered, its time, size,
            // answer, work limit and the work it used.
            if timed {
                let what = if query.starts_with("(set-option :produce-unsat-cores") { "(can the conditions hold?)".to_string() } else { query.lines().find(|l| l.starts_with("(assert (not")).unwrap_or("").chars().take(120).collect::<String>() };
                let said = out.split_whitespace().next().unwrap_or("?");
                let limit = query.split(LIMIT_OPTION).nth(1).and_then(|r| r.split(')').next()).unwrap_or("?");
                eprintln!("smt {:>6} ms {:>7} bytes {said:>7} rlimit {limit:>8} used {used:>8} {what}", start.elapsed().as_millis(), query.len());
                if let Some(err) = out.lines().find(|l| l.starts_with("(error")) {
                    eprintln!("smt error {err}");
                }
            }
            let cut_off = out.starts_with("unknown") && start.elapsed().as_millis() as u64 >= SAFETY_MS * 9 / 10;
            if !cut_off {
                store(query, &out);
                memo(&out);
            }
            out
        }
    };
    if rejection(&out).is_some() {
        REJECTED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
    out
}

/// The Z3 release Checkers pins (crate `z3-src`, #542). Another release, as a
/// development build may link (`--no-default-features`), can prove less or
/// take far longer within the same work limit.
const Z3_PINNED: (u32, u32) = (5, 3);

/// Warn once if the linked Z3 is not the pinned release.
/// Set Z3 up, once, before its first context: check its version, and turn
/// its warnings off. Z3 writes a warning (a pattern it drops, say) to one
/// stream for the whole process, set by whichever thread last began to
/// evaluate a script, so warnings while several threads ask queries write
/// to a stream another thread may have freed. Nothing of ours needs them:
/// an answer is read from the output alone (`answer`).
fn init_z3() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        // SAFETY: two NUL-terminated strings; no context exists yet.
        unsafe { z3_sys::Z3_global_param_set(c"warning".as_ptr(), c"false".as_ptr()) };
        let (mut major, mut minor, mut build, mut rev) = (0, 0, 0, 0);
        // SAFETY: writes four integers.
        unsafe { z3_sys::Z3_get_version(&mut major, &mut minor, &mut build, &mut rev) };
        if (major, minor) != Z3_PINNED {
            eprintln!(
                "warning: ckc is linked with Z3 {major}.{minor}.{build}, but Checkers pins Z3 {}.{}: proofs may fail or take far longer",
                Z3_PINNED.0, Z3_PINNED.1
            );
        }
    });
}

/// Evaluate one SMT-LIB script in a fresh Z3 context: Z3's output.
fn run_z3(query: &str) -> String {
    init_z3();
    let Ok(text) = std::ffi::CString::new(query) else { return "unknown\n(a NUL byte in the query)".into() };
    // SAFETY: the config and context are created, used and deleted on this
    // thread only; the returned string is copied before the context is deleted.
    let out = unsafe {
        let Some(cfg) = z3_sys::Z3_mk_config() else { return "unknown\n(Z3 could not start)".into() };
        let Some(ctx) = z3_sys::Z3_mk_context(cfg) else {
            z3_sys::Z3_del_config(cfg);
            return "unknown\n(Z3 could not start)".into();
        };
        z3_sys::Z3_set_error_handler(ctx, Some(ignore_error));
        let r = z3_sys::Z3_eval_smtlib2_string(ctx, text.as_ptr());
        let out = if r.is_null() { String::new() } else { std::ffi::CStr::from_ptr(r).to_string_lossy().into_owned() };
        z3_sys::Z3_del_context(ctx);
        z3_sys::Z3_del_config(cfg);
        out
    };
    without_warnings(&out)
}

/// Z3's output without its warnings, were it to print any (`init_z3`): a
/// warning is not an answer, nor part of a model or a core.
fn without_warnings(out: &str) -> String {
    out.split_inclusive('\n').filter(|l| !l.starts_with("WARNING:")).collect()
}

/// What Z3's output says.
fn answer(out: String) -> Answer {
    if out.starts_with("unknown\n(a NUL") || out.starts_with("unknown\n(Z3 could not") {
        return Answer::Unknown(out.lines().nth(1).unwrap_or("").trim_matches(|c| c == '(' || c == ')').to_string());
    }
    // Z3 reports a rejected command as `(error …)` and carries on without it,
    // so an answer that follows an error is not about the query we meant:
    // never trust it (an `unsat` would be unsound).
    if let Some(err) = rejection(&out) {
        return Answer::Unknown(format!("Z3 rejected the query (a checkers bug): {err}"));
    }
    let out = without_warnings(&out);
    let mut lines = out.splitn(2, '\n');
    let first = lines.next().unwrap_or("").trim().to_string();
    let rest = lines.next().unwrap_or("").to_string();
    match first.as_str() {
        "unsat" => Answer::Unsat,
        "sat" => Answer::Sat(rest),
        "unknown" | "timeout" => Answer::Unknown(first),
        other => Answer::Unknown(format!("{other} {rest}").trim().to_string()),
    }
}

/// Solve the queries on a few worker threads (each Z3 context is heavy).
fn ask_all<T: AsRef<str> + Sync>(texts: &[Option<T>]) -> Vec<Option<Answer>> {
    ask_all_out(texts).into_iter().map(|o| o.map(answer)).collect()
}

/// `ask_all`, with each query handed to the workers as `produce` makes it,
/// so they solve while the next is made (on this thread: the elaborator
/// isn't `Send`). Answers depend only on the queries' texts, as in
/// `ask_all_out`: a text asked again waits for the first. Each answer is
/// also given to `answered`, on this thread, as soon as it is in, so the
/// caller can let go of what only an unanswered query needs; and no more
/// queries wait for a worker than keep the workers busy, so the texts held
/// at once don't grow with the number of queries.
fn ask_produced(
    n: usize,
    produce: impl FnMut(usize) -> Option<String>,
    mut answered: impl FnMut(usize, &Answer),
) -> Vec<Option<Answer>> {
    let mut answers: Vec<Option<Answer>> = (0..n).map(|_| None).collect();
    ask_produced_out(n, produce, |i, out| {
        let a = answer(out);
        answered(i, &a);
        answers[i] = Some(a);
    });
    answers
}

/// `ask_produced`, giving Z3's output for each query to `answered` (and
/// keeping nothing of it).
fn ask_produced_out(n: usize, mut produce: impl FnMut(usize) -> Option<String>, mut answered: impl FnMut(usize, String)) {
    if n == 0 {
        return;
    }
    let workers = std::thread::available_parallelism().map_or(2, |n| n.get()).min(8).min(n);
    let waiting_max = 2 * workers;
    // The queries made and not yet taken, whether all are made, and the
    // answers not yet handed back.
    struct Shared {
        queue: std::collections::VecDeque<(usize, String)>,
        all: bool,
        done: Vec<(usize, String)>,
    }
    let shared = std::sync::Mutex::new(Shared { queue: Default::default(), all: false, done: Vec::new() });
    // Signalled when a query is queued (for the workers), and when one is
    // taken or answered (for this thread).
    let ready = std::sync::Condvar::new();
    let taken = std::sync::Condvar::new();
    let mut again: Vec<(usize, String)> = Vec::new();
    let mut take = |done: Vec<(usize, String)>| {
        for (i, out) in done {
            answered(i, out);
        }
    };
    let std = PROVING_STD.get();
    std::thread::scope(|s| {
        for _ in 0..workers {
            // Z3 recurses deeply on large terms: give it a big stack.
            let worker = std::thread::Builder::new().stack_size(512 << 20);
            let spawned = worker.spawn_scoped(s, || {
                PROVING_STD.set(std);
                loop {
                    let next = {
                        let mut q = shared.lock().unwrap_or_else(|e| e.into_inner());
                        loop {
                            if let Some(job) = q.queue.pop_front() {
                                break Some(job);
                            }
                            if q.all {
                                break None;
                            }
                            q = ready.wait(q).unwrap_or_else(|e| e.into_inner());
                        }
                    };
                    taken.notify_one();
                    let Some((i, t)) = next else { break };
                    let a = ask_out(&t);
                    drop(t);
                    shared.lock().unwrap_or_else(|e| e.into_inner()).done.push((i, a));
                    taken.notify_one();
                }
            });
            if spawned.is_err() {
                break;
            }
        }
        // The texts queued, by digest: not the texts themselves, which
        // would hold every query at once. Only the order of asking depends
        // on it: a text whose digest was seen waits for the others, and
        // `ask_out` finds its answer by the whole text.
        let mut seen = std::collections::HashSet::new();
        for i in 0..n {
            let Some(t) = produce(i) else { continue };
            if !seen.insert(digest128(&t)) {
                again.push((i, t));
                continue;
            }
            let done = {
                let mut q = shared.lock().unwrap_or_else(|e| e.into_inner());
                while q.queue.len() >= waiting_max {
                    q = taken.wait(q).unwrap_or_else(|e| e.into_inner());
                }
                q.queue.push_back((i, t));
                std::mem::take(&mut q.done)
            };
            ready.notify_one();
            take(done);
        }
        shared.lock().unwrap_or_else(|e| e.into_inner()).all = true;
        ready.notify_all();
    });
    let done = std::mem::take(&mut shared.into_inner().unwrap_or_else(|e| e.into_inner()).done);
    take(done);
    for (i, t) in again {
        let out = ask_out(&t);
        drop(t);
        take(vec![(i, out)]);
    }
}

/// Z3's output for each query, solved on a few worker threads.
fn ask_all_out<T: AsRef<str> + Sync>(texts: &[Option<T>]) -> Vec<Option<String>> {
    // A query asked again in the same batch waits for the first: in
    // parallel, whether its answer were reused would depend on timing.
    let mut seen = std::collections::HashSet::new();
    let again: Vec<bool> = texts.iter().map(|t| t.as_ref().is_some_and(|t| !seen.insert(t.as_ref()))).collect();
    // Most retry tiers have nothing left to solve. Don't start workers
    // for them, or more workers than there are distinct queries.
    if seen.is_empty() {
        return vec![None; texts.len()];
    }
    let workers = std::thread::available_parallelism().map_or(2, |n| n.get()).min(8).min(seen.len());
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results: Vec<std::sync::Mutex<Option<String>>> = texts.iter().map(|_| std::sync::Mutex::new(None)).collect();
    let std = PROVING_STD.get();
    std::thread::scope(|s| {
        for _ in 0..workers {
            // Z3 recurses deeply on large terms: give it a big stack.
            let worker = std::thread::Builder::new().stack_size(512 << 20);
            let spawned = worker.spawn_scoped(s, || {
                PROVING_STD.set(std);
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(t) = texts.get(i) else { break };
                    if let (Some(t), false) = (t, again[i]) {
                        let a = ask_out(t.as_ref());
                        *results[i].lock().unwrap_or_else(|e| e.into_inner()) = Some(a);
                    }
                }
            });
            if spawned.is_err() {
                break;
            }
        }
    });
    for (i, t) in texts.iter().enumerate() {
        if let (Some(t), true) = (t, again[i]) {
            *results[i].lock().unwrap_or_else(|e| e.into_inner()) = Some(ask_out(t.as_ref()));
        }
    }
    results.into_iter().map(|m| m.into_inner().unwrap_or_else(|e| e.into_inner())).collect()
}

/// FNV-1a, for the names of cached answers.
fn fnv(s: &str) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in s.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

/// Functions recursing by `decreasing` whose recursion ends without their
/// preconditions: every termination obligation in their bodies holds with
/// the preconditions left out. Recorded on the elaborator, so a
/// standard-library function decided once stays decided for its users.
fn ends_everywhere(e: &Elab, obs: &[&Obligation]) {
    use crate::elab::ObKind;
    // Each candidate's termination obligations, without its preconditions.
    let mut cands: Vec<(crate::core::DefId, Vec<Obligation>)> = Vec::new();
    for o in obs {
        let (ObKind::Measure { .. }, Some(owner)) = (&o.kind, o.owner) else { continue };
        let Some(spec) = e.specs.get(&owner) else { continue };
        let n_pre = spec.preds.iter().filter(|p| !p.is_post).count();
        if n_pre == 0 || o.facts.len() < n_pre {
            continue;
        }
        let mut reduced = (*o).clone();
        reduced.facts.skip(n_pre);
        match cands.iter_mut().find(|(d, _)| *d == owner) {
            Some((_, v)) => v.push(reduced),
            None => cands.push((owner, vec![reduced])),
        }
    }
    if cands.is_empty() {
        return;
    }
    let all: Vec<&Obligation> = cands.iter().flat_map(|(_, v)| v.iter()).collect();
    let user = &all[0].module;
    let defs = smt::Defs::default();
    // Each query without what is given last (`solve`) first, then, where
    // that proves nothing and it leaves something out, the full query. As
    // in `solve`, each query is asked as it is made, and keeps only the
    // full text (as the numbers of its lines, `smt::Text`) where that is
    // asked next: the candidates' queries in full, every variant, were all
    // held at once.
    let lines = std::rc::Rc::new(smt::Lines::default());
    let queries: RefCell<Vec<Option<smt::Query>>> = RefCell::new(Vec::with_capacity(all.len()));
    let mut answers = ask_produced(
        all.len(),
        |k| {
            let q = smt::Builder::new(e, user).sharing(&defs).query(all[k]).ok();
            let first = q.as_ref().map(|q| q.lean_text().get().into_owned());
            queries.borrow_mut().push(q);
            first
        },
        |k, a| {
            if let Some(q) = &mut queries.borrow_mut()[k] {
                if q.leaves_out() && !matches!(a, Answer::Unsat) {
                    q.keep_lines(&lines);
                } else {
                    q.forget_texts();
                }
            }
        },
    );
    let queries = queries.into_inner();
    let full: Vec<Option<&smt::Query>> =
        queries.iter().zip(&answers).map(|(q, a)| q.as_ref().filter(|q| q.leaves_out() && !matches!(a, Some(Answer::Unsat)))).collect();
    if full.iter().any(Option::is_some) {
        let asked = ask_produced(full.len(), |k| Some(full[k]?.text.get().into_owned()), |_, _| {});
        for (k, a) in asked.into_iter().enumerate() {
            if full[k].is_some() {
                answers[k] = a;
            }
        }
    }
    let mut k = 0;
    let mut set = e.ends_everywhere.lock().unwrap_or_else(|e| e.into_inner());
    for (d, v) in &cands {
        let ok = answers[k..k + v.len()].iter().all(|a| matches!(a, Some(Answer::Unsat)));
        k += v.len();
        if ok {
            set.insert(*d);
        }
    }
}

/// Prove the obligations of module `user` (§7.2).
/// Module `user`'s proofs phase: its proofs (`proved`), after W022 for
/// its branches that never run, which needs the program's unused code.
pub fn proofs(e: &Elab, user: &str) -> Verified {
    let _proving = Proving::module(user);
    let mut v = proved(e, user);
    let (asked0, reused0) = (ASKED.load(std::sync::atomic::Ordering::Relaxed), REUSED.load(std::sync::atomic::Ordering::Relaxed));
    let mut diags = unreachable(e, user);
    v.asked += ASKED.load(std::sync::atomic::Ordering::Relaxed) - asked0;
    v.reused += REUSED.load(std::sync::atomic::Ordering::Relaxed) - reused0;
    diags.append(&mut v.diags);
    v.diags = diags;
    v
}

/// Module `user`'s obligations proved: the first time, by `verify`, unless
/// a check verified it before under its key (#628: its text, what it
/// depends on, the tools), which is then what it gave; after that, as they
/// were. A module is proved once per program, whether first for a value
/// known at compile time (§8.9) or in the proofs phase, and a module
/// verified before builds no queries for either.
pub fn proved(e: &Elab, user: &str) -> Verified {
    if let Some(v) = proved_before(e, user) {
        return v;
    }
    let _proving = Proving::module(user);
    e.proving.borrow_mut().insert(user.to_string());
    let v = verify(e, user);
    e.proving.borrow_mut().remove(user);
    e.module_proofs.borrow_mut().insert(user.to_string(), v.clone());
    v
}

/// Module `user`'s obligations, if proved already in this program or
/// remembered from a check before (#628): what that gave. Proves nothing.
pub fn proved_before(e: &Elab, user: &str) -> Option<Verified> {
    if let Some(v) = e.module_proofs.borrow().get(user) {
        return Some(v.clone());
    }
    let r = module_keys(e).get(user).and_then(|k| recall(user, k))?;
    let v = Verified { diags: r.warnings, proved: r.proved, asked: 0, reused: 0 };
    e.module_proofs.borrow_mut().insert(user.to_string(), v.clone());
    Some(v)
}

/// Module `user`'s closed lemmas that running them doesn't decide
/// (`Ran::Open`), to prove. One reaching code not proved is set aside, as
/// where it would run: that code's error is reported.
fn undecided<'a>(e: &'a Elab, user: &str) -> Vec<&'a crate::elab::KeptOb> {
    let asked = |l: &&crate::elab::ClosedLemma| l.module == user && l.pres.iter().chain([&l.tm]).any(|t| e.unfixed(t));
    let mut lemmas = e.closed_lemmas.iter().filter(asked).peekable();
    if lemmas.peek().is_none() {
        return Vec::new();
    }
    let mut ev = crate::native::eval::Evaluator::new(&e.g);
    let mut runs = crate::elab::settle::Runs::default();
    let zonk = |t: &Tm| crate::core::zonk_metas(&e.g, 0, t);
    lemmas
        .filter(|l| {
            let statement: Vec<Tm> = l.pres.iter().chain([&l.tm]).map(zonk).collect();
            let Some(called) = e.may_run(user, l.span, l.def, &statement.iter().collect::<Vec<_>>(), &mut runs) else { return false };
            ev.may_call(called);
            matches!(e.run_closed(l, &mut ev), crate::elab::Ran::Open)
        })
        .filter_map(|l| l.open.as_ref())
        .collect()
}

fn verify(e: &Elab, user: &str) -> Verified {
    // The module's own functions whose calls' values the obligations need
    // are proved first, on demand (§8.9), so that those values are facts.
    settle_known(e, user);
    // Those proved already, so that the module's own functions could run
    // while it was checked or for the values above: taken as proved.
    let (early, open): (Vec<&crate::elab::KeptOb>, Vec<&crate::elab::KeptOb>) =
        e.obligations.iter().filter(|o| o.module == user && o.only_if_nat.as_ref().is_none_or(|t| smt::is_nat(e, t))).partition(|o| o.proved.get());
    let opened: Vec<Obligation> = open.into_iter().chain(undecided(e, user)).map(|o| e.kept_obligation(o)).collect();
    let obs: Vec<&Obligation> = opened.iter().collect();
    let mut v = Verified { diags: Vec::new(), proved: 0, asked: 0, reused: 0 };
    v.proved += early.len();
    let (asked0, reused0) = (ASKED.load(std::sync::atomic::Ordering::Relaxed), REUSED.load(std::sync::atomic::Ordering::Relaxed));
    v.diags.extend(vacuous(e, user));
    guess_measures(e, user, &mut v);
    if obs.is_empty() {
        return v;
    }
    // A goal the type checker's evaluation computes to `True` is proven by
    // computation.
    let (trivial, with_values, fails) = computed(e, obs);
    v.proved += trivial;
    if with_values.is_empty() {
        return v;
    }
    let obs: Vec<&Obligation> = with_values.iter().collect();
    let (defs, queries, answers, weak) = solve(e, user, &obs);
    let fails = refuted(e, user, &obs, &answers, fails);
    // Cases one `match` leaves out that may occur: one error (E0240).
    let mut uncovered: Vec<(Span, Vec<Text>, usize)> = Vec::new();
    // A call whose result isn't shown to be of its type (E0456, or at a
    // known instance requiring less): a postcondition failing for the
    // same value returned is the same error, reported once.
    let mut bad_calls: Vec<Span> = Vec::new();
    // Those whose results' values aren't shown to be of their types: two of
    // them that say the same of one use (`(t, t)`'s two parts) are one error.
    let mut bad_results: Vec<usize> = Vec::new();
    let mut post_fails: Vec<(usize, Span)> = Vec::new();
    // A postcondition outside what the prover handles is so for each value
    // returned: one error, listing them (its diagnostic, the obligations).
    let mut outside_posts: Vec<(usize, Vec<usize>)> = Vec::new();
    // A goal with a type error isn't asked (§7.3): the type error is its
    // only diagnostic. Without one reported, it would be a checkers bug,
    // shown as outside the fragment.
    let type_errors = e.diags.iter().any(|(_, d)| d.is_error());
    for (k, ((o, q), a)) in obs.iter().zip(&queries).zip(answers).enumerate() {
        if matches!(q, Err(why) if why.is_type_error()) && type_errors {
            continue;
        }
        // A goal that computes to `False` fails, whatever facts the prover
        // has: without a counterexample if it finds none.
        let proved = matches!((q, &a), (Ok(_), Some(Answer::Unsat))) && !fails[k];
        if let (Err(why), ObKind::Post { .. }) = (q, &o.kind) {
            let same = |j: usize| {
                let p = obs[j];
                p.span == o.span && p.module == o.module && p.text == o.text && matches!(&queries[j], Err(w) if w == why)
            };
            if let Some(g) = outside_posts.iter_mut().find(|g| same(g.1[0])) {
                g.1.push(k);
                continue;
            }
            outside_posts.push((v.diags.len(), vec![k]));
        }
        if !proved && !matches!((q, &a), (Ok(_), None)) {
            if matches!(o.kind, ObKind::AtAlias { .. } | ObKind::KnownResult { .. }) {
                let same = |j: &usize| {
                    let p = obs[*j];
                    p.span == o.span && p.module == o.module && p.text == o.text && p.kind == o.kind && p.notes == o.notes
                };
                if bad_results.iter().any(same) {
                    continue;
                }
                bad_results.push(k);
            }
            match &o.kind {
                ObKind::AtAlias { call: Some(_), .. } | ObKind::KnownResult { .. } => bad_calls.push(o.span),
                ObKind::Post { at, .. } => post_fails.push((v.diags.len(), *at)),
                _ => {}
            }
        }
        if let (ObKind::Uncovered { case, .. }, false) = (&o.kind, proved) {
            if let Some(u) = uncovered.iter_mut().find(|u| u.0 == o.span) {
                if !u.1.contains(case) {
                    u.1.push(case.clone());
                }
                continue;
            }
            uncovered.push((o.span, vec![case.clone()], v.diags.len()));
        }
        match (q, a) {
            (Err(why), _) => v.diags.push(outside(e, &[o], why)),
            (Ok(_), Some(Answer::Unsat)) if !proved => v.diags.push(failed(e, o, None)),
            (Ok(_), Some(Answer::Unsat)) => v.proved += 1,
            (Ok(q), Some(Answer::Sat(model))) => {
                // The query again, with its texts, which an answered one let
                // go of, and with how its model is shown.
                let (shown, broken) = counterexample(e, user, o, weak[k], &defs, model);
                let any = shown.is_some();
                let mut d = failed(e, o, shown);
                if let Some(n) = broken {
                    d = d.with_note(n);
                }
                if any && !q.dropped.is_empty() {
                    d = d.with_note(text!(
                        "some facts could not be given to the prover, so the counterexample may be impossible: they involve {}",
                        q.dropped.iter().map(|why| why.text()).collect::<Vec<_>>().joined("; ")
                    ));
                }
                v.diags.push(d);
            }
            (Ok(_), Some(Answer::Unknown(why))) => {
                let mut d = failed(e, o, None);
                d = d.with_note(text!("Z3 gave up ({})", verbatim(why)));
                v.diags.push(d);
            }
            (Ok(_), None) => {}
        }
    }
    // Without the values returned whose call is already reported.
    for (at, ks) in outside_posts.iter().filter(|g| g.1.len() > 1) {
        let os: Vec<&Obligation> = ks
            .iter()
            .map(|&k| obs[k])
            .filter(|o| !matches!(o.kind, ObKind::Post { at, .. } if bad_calls.contains(&at)))
            .collect();
        if let (false, Err(why)) = (os.is_empty(), &queries[ks[0]]) {
            v.diags[*at] = outside(e, &os, why);
            post_fails.retain(|p| p.0 != *at);
        }
    }
        for (_, cases, at) in &uncovered {
        let d = v.diags[*at].clone();
        v.diags[*at] = merge_uncovered(d, cases);
    }
    for (k, at) in post_fails.into_iter().rev() {
        if bad_calls.contains(&at) && k < v.diags.len() {
            v.diags.remove(k);
        }
    }
    v.asked = ASKED.load(std::sync::atomic::Ordering::Relaxed) - asked0;
    v.reused = REUSED.load(std::sync::atomic::Ordering::Relaxed) - reused0;
    v
}

/// Prove, on demand (`Elab::settle`), the functions of module `user`
/// whose calls in its obligations not yet proved are known at compile time
/// once they are (`known_calls`): before the proofs phase chooses what it
/// proves, so that each obligation is proved once.
fn settle_known(e: &Elab, user: &str) {
    for o in e.obligations.iter().filter(|o| o.module == user && !o.proved.get()) {
        known_calls(e, &e.kept_obligation(o));
    }
}

/// Which of `obs` fail though the prover proves them (`answers`): a goal
/// that computes to `False` (`fails`), where the facts don't contradict
/// each other (asked again, of `False`). Proved from the facts alone, a
/// goal of `False` holds too: the code is unreachable.
fn refuted(e: &Elab, user: &str, obs: &[&Obligation], answers: &[Option<Answer>], mut fails: Vec<bool>) -> Vec<bool> {
    let asked: Vec<usize> = (0..obs.len()).filter(|&k| fails[k] && matches!(answers[k], Some(Answer::Unsat))).collect();
    if asked.is_empty() {
        return fails;
    }
    let falsity = e.g.bool_val(false);
    let again: Vec<Obligation> = asked.iter().map(|&k| Obligation { goal: falsity.clone(), ..obs[k].clone() }).collect();
    let (_, _, vacuous, _) = solve(e, user, &again.iter().collect::<Vec<_>>());
    for (k, a) in asked.into_iter().zip(vacuous) {
        fails[k] = !matches!(a, Some(Answer::Unsat));
    }
    fails
}

/// `obs`' goals as the type checker's evaluation computes them, with
/// steps of its own and each one's module open (its functions' bodies are
/// visible in its obligations): how many compute to `True`, proven by
/// computation; the others, each with, as facts, the values of the calls
/// in it that are known at compile time (§7.1, §8.9: the calls' values,
/// never their functions' bodies); and whether each computes to `False`
/// (`refuted`). The prover is asked the goal as stated, for a
/// counterexample. First, which functions recursing by `decreasing` end
/// whatever their preconditions say: their definitions need no
/// precondition guard (M17).
fn computed(e: &Elab, obs: Vec<&Obligation>) -> (usize, Vec<Obligation>, Vec<bool>) {
    let wk = &e.g.well_known;
    let mut trivial = 0;
    let mut rest = Vec::new();
    let mut fails = Vec::new();
    for o in obs {
        let goal = crate::core::with_module_open(&e.g, &o.module, || crate::core::force_within(&e.g, o.goal.clone()));
        match goal {
            crate::core::Val::Con(c, _) if Some(c) == wk.true_con => trivial += 1,
            crate::core::Val::Con(c, _) => {
                rest.push(o.clone());
                fails.push(Some(c) == wk.false_con);
            }
            _ => {
                rest.push(o.clone());
                fails.push(false);
            }
        }
    }
    ends_everywhere(e, &rest.iter().collect::<Vec<_>>());
    let posts = free::post_types(e);
    for o in &mut rest {
        let copies = free::copies(e, o, &posts);
        let first = o.facts.len();
        o.facts.extend(copies.facts);
        o.free = crate::elab::FreeFacts { copies: (first, o.facts.len()), at: copies.at };
        o.post_types = copies.posts;
        let known = known_calls(e, o);
        o.facts.extend(known);
    }
    (trivial, rest, fails)
}

/// Prove `obs` and the measures of `guesses`, of module `user`, now,
/// before the proofs phase, so that its functions can run while it is
/// checked (§8.9): how many obligations each guess took, if everything is
/// proved; else None (the proofs phase then asks again, and reports what
/// fails).
pub fn prove_now(e: &Elab, user: &str, obs: &[&Obligation], guesses: &[&crate::elab::termination::GuessGroup]) -> Option<Vec<usize>> {
    let _proving = Proving::module(user);
    let mut counts = Vec::with_capacity(guesses.len());
    for g in guesses {
        let mut v = Verified { diags: Vec::new(), proved: 0, asked: 0, reused: 0 };
        if !guess_group(e, user, g, &mut v) {
            return None;
        }
        counts.push(v.proved);
    }
    let (_, with_values, fails) = computed(e, obs.to_vec());
    if with_values.is_empty() {
        return Some(counts);
    }
    let obs: Vec<&Obligation> = with_values.iter().collect();
    let (_, queries, answers, _) = solve(e, user, &obs);
    if refuted(e, user, &obs, &answers, fails).contains(&true) {
        return None;
    }
    let all = queries.iter().zip(answers).all(|(q, a)| matches!((q, a), (Ok(_), Some(Answer::Unsat))));
    all.then_some(counts)
}

/// Ask Z3 about `obs`, of module `user`: each one's query (or why it has
/// none), its answer, and whether that answer is a model of the query
/// without the quantified axioms (step 7), Z3 having given up on the full
/// one.
#[allow(clippy::type_complexity)]
fn solve(
    e: &Elab,
    user: &str,
    obs: &[&Obligation],
) -> (smt::Defs, Vec<Result<smt::Query, smt::Outside>>, Vec<Option<Answer>>, Vec<bool>) {
    let mut weak = vec![false; obs.len()];
    // Translate on this thread (the elaborator isn't `Send`), solve in
    // parallel: each query's first ask (step 1) as soon as it is made.
    let defs = smt::Defs::default();
    let queries: RefCell<Vec<Result<smt::Query, smt::Outside>>> = RefCell::new(Vec::with_capacity(obs.len()));
    // The postconditions of calls in reflected bodies (#343), tables'
    // elements (#638) and some of what sizes are (#1539) are given last:
    // most goals need none of them, their axioms make Z3 search more in
    // every query, and a table's elements cost Z3 work to take in, a large
    // table's more than the first query's limit. Steps 1 to 5 ask the query
    // without them (the full query where there are none): `unsat` is a
    // proof, as from any weaker query; where there are some, a model may break them, so `sat` is no
    // counterexample: the full query decides (6b with the small work limit,
    // 6d with the full one), and the query without them, asked with the
    // full work limit between the two (6c), can still prove the goal.
    fn lean_of(q: &smt::Query) -> &smt::Text {
        q.lean_text()
    }
    // 1. Everything but what is given last, with a small work limit (#639):
    //    most goals need little work, and this query's answer is final
    //    either way where it leaves nothing out: `unsat` is a proof, `sat` a
    //    real counterexample.
    // Whether each query has something given last.
    let bodies: RefCell<Vec<bool>> = RefCell::new(Vec::with_capacity(obs.len()));
    let lines = std::rc::Rc::new(smt::Lines::default());
    let dump = std::env::var_os("CHECKERS_SMT_DUMP").is_some();
    let firsts = ask_produced(
        obs.len(),
        |k| {
            let q = smt::Builder::new(e, user).sharing(&defs).with_body_posts().query(obs[k]);
            if dump {
                let o = obs[k];
                eprintln!(";; ── {:?} at {:?}\n{}", o.kind, o.span, q.as_ref().map_or(";; outside the fragment".into(), |q| q.text.get()));
            }
            let first = q.as_ref().ok().map(|q| with_limit(&lean_of(q).get(), FIRST_RLIMIT));
            bodies.borrow_mut().push(q.as_ref().is_ok_and(smt::Query::leaves_out));
            queries.borrow_mut().push(q);
            first
        },
        // An answer that is final (below) needs none of the query's texts:
        // let go of them now, so that a module's queries aren't all held
        // until the last is answered. The others are kept for the steps
        // after, as the numbers of their lines in one table (`Text`): the
        // open queries' texts repeat most of their lines.
        |k, a| {
            if let Ok(q) = &mut queries.borrow_mut()[k] {
                if matches!(a, Answer::Unsat) || matches!(a, Answer::Sat(_)) && !bodies.borrow()[k] {
                    q.forget_texts();
                } else {
                    q.keep_lines(&lines);
                }
            }
        },
    );
    let (queries, bodies) = (queries.into_inner(), bodies.into_inner());
    // Each open query's texts are joined again only as a step asks one.
    let ask_joined = |texts: &[Option<&smt::Text>], limit: Option<u64>| -> Vec<Option<Answer>> {
        if texts.iter().all(Option::is_none) {
            return texts.iter().map(|_| None).collect();
        }
        ask_produced(
            texts.len(),
            |k| {
                let t = texts[k]?.get();
                Some(match limit {
                    Some(limit) => with_limit(&t, limit),
                    None => t.into_owned(),
                })
            },
            |_, _| {},
        )
    };
    // Left for the full query.
    let mut with_bodies = vec![false; obs.len()];
    let mut answers: Vec<Option<Answer>> = firsts
        .into_iter()
        .enumerate()
        .map(|(k, a)| match a {
            Some(Answer::Unsat) => Some(Answer::Unsat),
            // The weaker queries would have models too.
            Some(Answer::Sat(_)) if bodies[k] => {
                with_bodies[k] = true;
                None
            }
            Some(a @ Answer::Sat(_)) => Some(a),
            _ => None,
        })
        .collect();
    // The obligations a query has proved.
    let mut proven: Vec<bool> = answers.iter().map(|a| matches!(a, Some(Answer::Unsat))).collect();
    // Usually the first answers settle the whole batch. Don't copy the
    // queries or prepare retry tiers when none of them can be used.
    if queries.iter().zip(&answers).all(|(q, a)| q.is_err() || a.is_some()) {
        return (defs, queries, answers, weak);
    }
    // The texts of the queries not answered yet (the others' are gone).
    let open = |k: usize| answers[k].is_none();
    let texts: Vec<Option<&smt::Text>> = queries.iter().enumerate().map(|(k, q)| q.as_ref().ok().filter(|_| open(k)).map(|q| &q.text)).collect();
    let fallbacks: Vec<Option<&smt::Text>> =
        queries.iter().enumerate().map(|(k, q)| q.as_ref().ok().filter(|_| open(k)).and_then(|q| q.without_axioms.as_ref())).collect();
    let lean: Vec<Option<&smt::Text>> = queries.iter().enumerate().map(|(k, q)| q.as_ref().ok().filter(|_| open(k)).map(lean_of)).collect();
    // Z3 gave up: weaker queries, weakest first. `unsat` from a weaker query
    // is still a proof (§7.2).
    // 2. Definitions uninterpreted: fast when the facts in scope suffice.
    //    Without the quantified axioms, as 3 to 5: with every definition
    //    uninterpreted and those axioms in, Z3 can't build a model through
    //    them, and searches until its limit wherever the goal needs a
    //    definition's body; without them it mostly answers either way.
    // 3. Only the definitions the goal mentions: Z3 doesn't unfold the
    //    functions whose results the facts in scope give.
    // 4. Only the definitions the facts in scope mention: the premises
    //    unfolded, not the goal's functions, which Z3 can unfold without end.
    // 5. Every definition, without the quantified postconditions of other
    //    functions, which can send Z3 searching (#602).
    // Each with the small work limit, then again with a larger one where Z3
    // gave up: a query that can't prove its goal often searches until its
    // limit.
    const TIERS: usize = 4;
    let weaker: Vec<[Option<&smt::Text>; TIERS]> = queries
        .iter()
        .zip(&answers)
        .zip(&with_bodies)
        .map(|((q, a), w)| match (q, a) {
            (Ok(q), None) if !w => [q.facts_lean.as_ref(), q.focused.as_ref(), q.premised.as_ref(), q.without_axioms.as_ref()],
            _ => [None; TIERS],
        })
        .collect();
    // Whether each weaker query gave up with the small limit.
    let mut gave_up: Vec<[bool; TIERS]> = vec![[true; TIERS]; obs.len()];
    for limit in [FIRST_RLIMIT, QUICK_RLIMIT] {
        for tier in 0..TIERS {
            let ask_q: Vec<Option<&smt::Text>> = weaker
                .iter()
                .enumerate()
                .map(|(k, w)| {
                    let t = w[tier]?;
                    // Asked already: proved, the same text as a weaker tier,
                    // or answered `sat` with the small limit.
                    if proven[k] || w[..tier].contains(&Some(t)) || !gave_up[k][tier] {
                        return None;
                    }
                    Some(t)
                })
                .collect();
            for (k, a) in ask_joined(&ask_q, Some(limit)).into_iter().enumerate() {
                match a {
                    Some(Answer::Unsat) => proven[k] = true,
                    Some(Answer::Sat(_)) => gave_up[k][tier] = false,
                    _ => {}
                }
            }
        }
    }
    // 5b. Where no query proved it, the full query for a model, where it
    //     has lemmas (facts that follow from the definitions it gives):
    //     without them, and with the functions they describe defined. Its
    //     answer is as final, and Z3 finds a model of it where checking one
    //     against a lemma would take enumerating a function's arguments, or
    //     induction.
    let for_model: Vec<Option<&smt::Query>> = queries
        .iter()
        .enumerate()
        .map(|(k, q)| match q {
            Ok(q) if !proven[k] && answers[k].is_none() && !with_bodies[k] && !q.lemmas.is_empty() => Some(q),
            _ => None,
        })
        .collect();
    if for_model.iter().any(Option::is_some) {
        let asked = ask_produced(for_model.len(), |k| for_model[k]?.without_lemmas(&lean_of(for_model[k]?).get()).map(|t| with_limit(&t, FIRST_RLIMIT)), |_, _| {});
        for (k, a) in asked.into_iter().enumerate() {
            match a {
                Some(Answer::Unsat) => {
                    proven[k] = true;
                    answers[k] = a;
                }
                Some(Answer::Sat(_)) if bodies[k] => with_bodies[k] = true,
                Some(a @ Answer::Sat(_)) => answers[k] = Some(a),
                _ => {}
            }
        }
    }
    // 6. Everything, with the full work limit: the query whose
    //    counterexample is real. Where the query leaves something out,
    //    that is the full query: with the small work limit (6b), then the
    //    query without what it leaves out with the full one (6c), then the
    //    full query with the full one (6d).
    let rest: Vec<Option<&smt::Text>> = lean
        .iter()
        .enumerate()
        .map(|(k, t)| if proven[k] || answers[k].is_some() || with_bodies[k] || bodies[k] { None } else { *t })
        .collect();
    for (k, a) in ask_joined(&rest, None).into_iter().enumerate() {
        if proven[k] {
            answers[k] = Some(Answer::Unsat);
        } else if matches!(a, Some(Answer::Unsat)) {
            proven[k] = true;
            answers[k] = a;
        } else if a.is_some() {
            answers[k] = a;
        }
    }
    // The queries whose part without what they leave out is still open:
    // asked again with the full limit (6c) where the full query proves
    // nothing with the small one.
    let lean_open: Vec<bool> = (0..obs.len()).map(|k| bodies[k] && lean[k].is_some() && !proven[k] && answers[k].is_none() && !with_bodies[k]).collect();
    for (k, open) in lean_open.iter().enumerate() {
        if *open {
            with_bodies[k] = true;
        }
    }
    // 6b. With what is given last, where the query has some and it could
    //     matter: with the small work limit.
    // 6c. Then the query without what it leaves out, with the full work
    //     limit, where it is still open: `unsat` is a proof. A goal the full
    //     query doesn't prove within the small limit is mostly one its
    //     axioms send Z3 searching, and proved without them (in
    //     `smt/printed.ck`, dozens of termination goals: each full query
    //     ran to the full limit and took Z3 940 MB, while the query without
    //     what it leaves out proved the goal in 140k to 330k work).
    // 6d. Then the full query with the full work limit, where neither
    //     settled it: its counterexample is real.
    for limit in [FIRST_RLIMIT, RLIMIT] {
        if limit == RLIMIT {
            let lean_rest: Vec<Option<&smt::Text>> = lean
                .iter()
                .enumerate()
                .map(|(k, t)| if lean_open[k] && with_bodies[k] && answers[k].is_none() { *t } else { None })
                .collect();
            for (k, a) in ask_joined(&lean_rest, None).into_iter().enumerate() {
                if matches!(a, Some(Answer::Unsat)) {
                    proven[k] = true;
                    answers[k] = a;
                    with_bodies[k] = false;
                }
            }
        }
        let full: Vec<Option<&smt::Text>> = texts.iter().enumerate().map(|(k, t)| if with_bodies[k] { *t } else { None }).collect();
        for (k, a) in ask_joined(&full, Some(limit)).into_iter().enumerate() {
            if full[k].is_none() {
                continue;
            }
            match a {
                Some(Answer::Unsat) => {
                    proven[k] = true;
                    answers[k] = a;
                    with_bodies[k] = false;
                }
                Some(Answer::Sat(_)) => {
                    answers[k] = a;
                    with_bodies[k] = false;
                }
                a if limit == RLIMIT => answers[k] = a,
                _ => {}
            }
        }
    }
    // 7. Z3 gave up on everything: a counterexample without the axioms, with
    //    the full work limit, is better than nothing (§7.2).
    let retry: Vec<Option<&smt::Text>> = answers
        .iter()
        .zip(&fallbacks)
        .map(|(a, f)| if matches!(a, Some(Answer::Unknown(_))) { *f } else { None })
        .collect();
    if retry.iter().any(|r| r.is_some()) {
        for ((a, w), r) in answers.iter_mut().zip(&mut weak).zip(ask_joined(&retry, None)) {
            if let Some(r @ Answer::Sat(_)) = r {
                *a = Some(r);
                *w = true;
            }
        }
    }
    (defs, queries, answers, weak)
}

/// Guess each recursive group's measure (#641): the first candidate, alone
/// and then in pairs compared lexicographically, that the prover shows every
/// recursive call makes smaller while staying a natural number. E0301 if
/// none is.
fn guess_measures(e: &Elab, user: &str, v: &mut Verified) {
    let early = e.early.borrow();
    for gr in e.guess_groups.iter().filter(|g| g.module == user) {
        match early.guesses.get(&gr.members) {
            Some(n) => v.proved += n,
            None => {
                guess_group(e, user, gr, v);
            }
        }
    }
}

/// Guess group `gr`'s measure (#641), as `guess_measures`: whether one is
/// proved.
fn guess_group(e: &Elab, user: &str, gr: &crate::elab::termination::GuessGroup, v: &mut Verified) -> bool {
    use crate::core::{eval, Lit, Prim, Tm, Val};
    use crate::elab::termination::Measure;
    let is_size = |t: &Tm| e.is_size_tm(t);
    // Combinations to try: one measure per member.
    let mut combos: Vec<Vec<Measure>> = Vec::new();
    if gr.members.len() == 1 {
        let cs = &gr.candidates[0];
        combos.extend(cs.iter().map(|c| vec![c.clone()]));
        let firsts = &cs[..cs.len().min(6)];
        for a in firsts {
            for b in firsts {
                if a.1 != b.1 {
                    let mut comps = a.0.clone();
                    comps.extend(b.0.iter().cloned());
                    combos.push(vec![(comps, text!("({}, {})", a.1, b.1))]);
                }
            }
        }
    } else {
        // One candidate per member, as long as the product is small: all
        // numbers, then all sizes, which only compare with each other.
        for sizes in [false, true] {
            let mut acc: Vec<Vec<Measure>> = vec![Vec::new()];
            for cs in &gr.candidates {
                let mut next = Vec::new();
                for a in &acc {
                    for c in cs.iter().filter(|c| c.0.iter().all(|t| is_size(t) == sizes)) {
                        let mut x = a.clone();
                        x.push(c.clone());
                        next.push(x);
                    }
                }
                next.truncate(64);
                acc = next;
            }
            combos.extend(acc);
        }
    }
    let idx = |d| gr.members.iter().position(|m| *m == d).unwrap_or(0);
    let wk = &e.g.well_known;
    let (Some(tc), Some(fc)) = (wk.true_con, wk.false_con) else { return false };
    let and = |a: Tm, b: Tm| {
        Tm::Case(
            std::rc::Rc::new(a),
            std::rc::Rc::new(crate::core::CaseTm { branches: vec![(fc, 0, Tm::ConApp(fc, vec![])), (tc, 0, b)], lits: vec![], default: None, moot: Vec::new(), arms: Vec::new(), names: Default::default() }),
        )
    };
    let or = |a: Tm, b: Tm| {
        Tm::Case(
            std::rc::Rc::new(a),
            std::rc::Rc::new(crate::core::CaseTm { branches: vec![(fc, 0, b), (tc, 0, Tm::ConApp(tc, vec![]))], lits: vec![], default: None, moot: Vec::new(), arms: Vec::new(), names: Default::default() }),
        )
    };
    // The obligation at each call, for each combination.
    let mut obs: Vec<Vec<Obligation>> = Vec::new();
    // A combination whose measure is the same expression at a call as in
    // the caller (`len src` passed `src`) can't be smaller there: not asked.
    let mut doomed: Vec<Option<Span>> = Vec::new();
    // Every call each combination is the same at.
    let mut sames: Vec<Vec<Span>> = Vec::new();
    for combo in &combos {
        let mut v = Vec::new();
        let mut same_at = None;
        let mut same = Vec::new();
        for c in &gr.calls {
            let (mine, theirs) = (&combo[idx(c.caller)], &combo[idx(c.callee)]);
            let lvl = c.ob.ctx.len();
            let n_caller = e.specs.get(&c.caller).map_or(0, |s| s.n_binders);
            let here: crate::core::Env = (0..n_caller).map(Val::var).collect::<crate::core::Env>();
            let there: crate::core::Env = crate::core::Env::from(c.args.clone());
            // A value a `let` holds is that local, so the measures are as
            // big as written (the goal's `env` gives each its value).
            let holds = c.ob.let_holds(&e.g);
            let a: Vec<Tm> = theirs.0.iter().map(|t| c.ob.quote_held(&e.g, &holds, lvl, &eval(&e.g, &there, t))).collect();
            let b: Vec<Tm> = mine.0.iter().map(|t| c.ob.quote_held(&e.g, &holds, lvl, &eval(&e.g, &here, t))).collect();
            if c.caller == c.callee && a.iter().zip(&b).all(|(x, y)| format!("{x:?}") == format!("{y:?}")) {
                same_at = same_at.or(Some(c.ob.span));
                same.push(c.ob.span);
            }
            // Each part a natural number here, and the callee's below. A
            // guess has as many parts in each member: one, or a pair for a
            // function that calls itself alone.
            let k = a.len();
            let mut lt = Tm::PrimApp(Prim::Lt, vec![a[k - 1].clone(), b[k - 1].clone()], crate::core::Pos::NONE);
            for j in (0..k - 1).rev() {
                let less = Tm::PrimApp(Prim::Lt, vec![a[j].clone(), b[j].clone()], crate::core::Pos::NONE);
                let same = Tm::PrimApp(Prim::Eq, vec![a[j].clone(), b[j].clone()], crate::core::Pos::NONE);
                lt = or(less, and(same, lt));
            }
            let mut goal = lt;
            for bj in b.iter().rev() {
                // A size is never below zero.
                if is_size(bj) {
                    continue;
                }
                goal = and(Tm::PrimApp(Prim::Le, vec![Tm::Lit(Lit::Num(0)), bj.clone()], crate::core::Pos::NONE), goal);
            }
            let env: crate::core::Env = c.ob.ctx.iter().enumerate().map(|(l, x)| x.def.cloned().unwrap_or_else(|| Val::var(l))).collect();
            let mut o = c.ob.clone();
            o.goal = eval(&e.g, &env, &goal);
            let func = e.named_def(c.caller);
            let via = match &c.ob.kind {
                ObKind::Measure { via, .. } => via.clone(),
                _ => None,
            };
            o.kind = ObKind::Measure { func, measure: mine.1.clone(), via, uneven: None };
            o.text = mine.1.clone();
            v.push(o);
        }
        obs.push(v);
        doomed.push(same_at);
        sames.push(same);
    }
    // Ask about the numbers, then the sizes, then the pairs, each first
    // with a small work limit (a measure that holds is usually quick to
    // show, and one that doesn't is slow to give up on), then the rest with
    // the quick one; take the first proved.
    let defs = smt::Defs::default();
    let base: Vec<usize> = obs.iter().scan(0, |k, os| {
        let at = *k;
        *k += os.len();
        Some(at)
    }).collect();
    // Each query's two texts, made when it is first asked about: a measure
    // proved in one step needs none of the next steps' made.
    let all: Vec<&Obligation> = obs.iter().flatten().collect();
    let made: Vec<std::cell::OnceCell<(Option<String>, Option<String>)>> = vec![Default::default(); all.len()];
    let texts = |k: usize| {
        made[k].get_or_init(|| {
            let q = smt::Builder::new(e, user).sharing(&defs).query(all[k]).ok();
            // Asked first without some of what sizes are, as any query is.
            let first = q.as_ref().map(|q| q.lean_text().get().into_owned());
            (quick(first), quick(q.map(|q| q.no_tables.unwrap_or(q.text).into_string())))
        })
    };
    let mut answers: Vec<Option<Answer>> = all.iter().map(|_| None).collect();
    let singles = combos.iter().take_while(|c| c.iter().all(|m| m.0.len() == 1)).count();
    let numbers = combos[..singles].iter().take_while(|c| !c.iter().any(|m| is_size(&m.0[0]))).count();
    let small = |t: &Option<String>| {
        t.as_ref().map(|t| relimit(t, QUICK_RLIMIT, PROBE_RLIMIT))
    };
    let proved = |answers: &[Option<Answer>], ci: usize| {
        !obs[ci].is_empty() && answers[base[ci]..base[ci] + obs[ci].len()].iter().all(|a| matches!(a, Some(Answer::Unsat)))
    };
    let mut chosen: Option<usize> = None;
    'tiers: for limit in [true, false] {
        for tier in [0..numbers, numbers..singles, singles..combos.len()] {
            let ks: Vec<usize> = tier
                .clone()
                .filter(|ci| doomed[*ci].is_none())
                .flat_map(|ci| base[ci]..base[ci] + obs[ci].len())
                .filter(|k| !matches!(answers[*k], Some(Answer::Unsat)))
                .collect();
            let asked: Vec<Option<String>> = ks.iter().map(|k| if limit { small(&texts(*k).0) } else { texts(*k).1.clone() }).collect();
            for (k, a) in ks.iter().zip(ask_all(&asked)) {
                answers[*k] = a;
            }
            if let Some(ci) = tier.clone().find(|ci| proved(&answers, *ci)) {
                chosen = Some(ci);
                break 'tiers;
            }
        }
    }
    // Each measure's calls it wasn't shown smaller at, and of those the
    // one to name: first in the group's preference (#124), the call
    // losing the parameter recursed on.
    let inside = |a: Span, b: Span| a == b || b.start <= a.start && a.end <= b.end;
    let unproved: Vec<Vec<Span>> = obs
        .iter()
        .enumerate()
        .map(|(ci, os)| {
            let ans = &answers[base[ci]..base[ci] + os.len()];
            os.iter().zip(ans).filter(|(_, a)| !matches!(a, Some(Answer::Unsat))).map(|(o, _)| o.span).collect()
        })
        .collect();
    let pick = |fails: &[Span]| {
        gr.prefer
            .iter()
            .find_map(|p| fails.iter().find(|f| inside(**f, *p) || inside(*p, **f)))
            .or(fails.first())
            .copied()
    };
    let mut tried: Vec<(Text, Option<Span>)> = Vec::new();
    for (ci, fails) in unproved.iter().enumerate() {
        let failed = doomed[ci].or_else(|| pick(fails));
        tried.push((combos[ci].iter().map(|m| text!("`{}`", m.1)).collect::<Vec<_>>().joined(" and "), failed));
    }
    let first_call = gr.calls.first().map(|c| c.ob.span);
    match chosen {
        Some(ci) => {
            v.proved += obs[ci].len();
        }
        None => {
            // The cycle structural recursion found, which says more than sizes.
            if let Some(d) = &gr.unshrunk {
                v.diags.push(d.clone());
                return false;
            }
            // At a call no measure was shown smaller at: for the measures
            // that leave the fewest calls unproved, the one `pick` names.
            let fewest = (0..obs.len())
                .filter(|ci| doomed[*ci].is_none() && !obs[*ci].is_empty())
                .min_by_key(|ci| unproved[*ci].len());
            // Every measure fails at one call passing its parameters on
            // unchanged: that call.
            let same = sames.first().and_then(|ss| ss.iter().copied().find(|s| sames.iter().all(|o| o.contains(s))));
            let Some(at) = fewest.and_then(|ci| pick(&unproved[ci])).or(same).or_else(|| gr.prefer.first().and_then(|p| {
                gr.calls.iter().map(|c| c.ob.span).find(|s| inside(*s, *p) || inside(*p, *s))
            })).or(first_call)
            else {
                return false;
            };
            let names: Vec<Text> = gr.members.iter().map(|d| text!("`{}`", e.named_def(*d))).collect();
            // A measure that fails at another call: labelled there.
            let mut elsewhere: Vec<(Span, Vec<Text>)> = Vec::new();
            for (ci, (m, f)) in tried.iter().take(8).enumerate() {
                if let Some(sp) = f.filter(|sp| *sp != at && !sames[ci].contains(&at)) {
                    match elsewhere.iter_mut().find(|(s, _)| *s == sp) {
                        Some((_, ms)) => ms.push(m.clone()),
                        None => elsewhere.push((sp, vec![m.clone()])),
                    }
                }
            }
            let shown: Vec<Text> = tried.iter().take(8).map(|(m, _)| m.clone()).collect();
            let note = if elsewhere.is_empty() {
                text!("measures tried, none shown smaller here: {}", shown.joined(", "))
            } else {
                text!("measures tried, none shown smaller at every recursive call: {}", shown.joined(", "))
            };
            let labelled = |mut d: Diagnostic| {
                for (sp, ms) in &elsewhere {
                    d = d.with_secondary(*sp, text!("{} not shown smaller here", ms.joined(", ")));
                }
                d
            };
            // A lemma using itself: an induction (#76).
            let lemma = gr.members.len() == 1 && e.fn_meta.get(&gr.members[0]).is_some_and(|m| !m.is_fn);
            if lemma {
                let name = &names[0];
                let d = Diagnostic::error("E0301", text!("{name} uses itself, but no measure found that each use makes smaller, so this is not an induction"), at)
                    .with_label(text!("the induction hypothesis"))
                    .with_note(note)
                    .with_help(text!("use {name} only on a part of a parameter you matched on, or add `{}` as the first line of its proof", e.prelude_example("decreasing <measure>", false)));
                v.diags.push(labelled(d));
                return false;
            }
            let who = if names.len() == 1 { text!("{} terminates", names[0]) } else { text!("{} terminate", names.joined(", ")) };
            let mut d = Diagnostic::error("E0301", text!("cannot show that {who}: no measure found that every recursive call makes smaller"), at)
                .with_label(text!("recursive call"));
            if let Some(ObKind::Measure { via: Some(v), .. }) = gr.calls.iter().find(|c| c.ob.span == at).map(|c| &c.ob.kind) {
                d = d.with_note(v.clone());
            }
            d = labelled(d.with_note(note));
            v.diags.push(d.with_help(text!("add `{}` as the first line of the function, or mark it `partial`", e.prelude_example("decreasing <measure>", false))));
        }
    }
    chosen.is_some()
}

/// E0457: declarations whose conditions can never all hold, found by
/// proving `false` from them alone. Labelled by the conditions Z3's unsat
/// core names; a query Z3 gives up on reports nothing.
fn vacuous(e: &Elab, user: &str) -> Vec<Diagnostic> {
    let checks: Vec<&Vacuity> = e.vacuities.iter().filter(|c| c.ob.module == user).collect();
    if checks.is_empty() {
        return Vec::new();
    }
    let defs = smt::Defs::default();
    // The conditions with a type error are left out (§7.3): each check's
    // others, by index. Nothing is asked without one.
    let mut conds: Vec<Vec<usize>> = Vec::new();
    let dump = std::env::var_os("CHECKERS_SMT_DUMP").is_some();
    let mut outs: Vec<Option<String>> = vec![None; checks.len()];
    ask_produced_out(
        checks.len(),
        |k| {
            let c = checks[k];
            let q = smt::Builder::new(e, user).sharing(&defs).named_facts().query(&e.kept_obligation(&c.ob));
            let ill_typed = q.as_ref().map_or(&[][..], |q| &q.ill_typed[..]);
            conds.push((0..c.conds.len()).filter(|k| c.conds[*k].is_some() && !ill_typed.contains(k)).collect());
            let t = q.ok().filter(|_| !conds.last().is_some_and(|ks| ks.is_empty())).map(|q| with_limit(&q.facts_only.as_ref().unwrap_or(q.lean_text()).get(), VACUITY_RLIMIT));
            if dump {
                eprintln!(";; ── can `{}`'s conditions hold, at {:?}\n{}", c.name.plain(), c.at, t.as_deref().unwrap_or(";; outside the fragment"));
            }
            t
        },
        |k, out| outs[k] = Some(out),
    );
    let mut out: Vec<Diagnostic> = Vec::new();
    // A type whose conditions can't hold: its constructors aren't reported too.
    let mut reported: Vec<Span> = Vec::new();
    for ((c, o), ks) in checks.iter().zip(outs).zip(&conds) {
        let Some(o) = o else { continue };
        if !matches!(answer(o.clone()), Answer::Unsat) {
            continue;
        }
        let core = o.split_once('\n').map_or("", |r| r.1);
        if reported.contains(&c.at) || c.within.is_some_and(|t| reported.contains(&t)) {
            continue;
        }
        reported.push(c.at);
        // The core's facts, in the order written, and whether it needs
        // what the types say too.
        let names: Vec<&str> = core
            .lines()
            .next()
            .unwrap_or("")
            .split(|ch: char| ch.is_whitespace() || ch == '(' || ch == ')')
            .map(|w| w.trim_matches('|'))
            .collect();
        let core: Vec<usize> = names.iter().filter_map(|w| w.strip_prefix("fact.")?.parse().ok()).collect();
        let typed = names.iter().any(|w| w.starts_with("given."));
        let written = |k: &usize| c.conds[*k].as_ref();
        let mut texts: Vec<&Text> = Vec::new();
        for t in ks.iter().filter(|k| core.contains(k)).filter_map(written) {
            if !texts.contains(&t) {
                texts.push(t);
            }
        }
        // Only what the types say is needed (a class's type's predicates
        // are its values' type): each condition contributes to it.
        if texts.is_empty() && typed {
            texts = ks.iter().filter_map(written).collect();
            texts.dedup();
        }
        out.push(vacuity_diag(c, &texts, typed));
    }
    out
}

/// The error for conditions of `c` that can't all hold; `texts`: those
/// the prover needed, as written; `typed`: and what the types say.
fn vacuity_diag(c: &Vacuity, texts: &[&Text], typed: bool) -> Diagnostic {
    let n = &c.name;
    let (message, never) = match &c.kind {
        VacuityKind::Pre { params, lemma } => {
            let who = match params.as_slice() {
                [] => text!("`{n}`'s preconditions can never hold"),
                [p] => text!("no `{p}` meets `{n}`'s preconditions"),
                _ => text!("no arguments meet `{n}`'s preconditions"),
            };
            let never = if *lemma { text!("`{n}` could never be used") } else { text!("a call of `{n}` could never be made") };
            (who, never)
        }
        VacuityKind::TypeParams => (text!("no arguments meet the conditions on `{n}`'s parameters"), text!("`{n}` could never be applied")),
        VacuityKind::Fields => (text!("no fields meet `{n}`'s invariants"), text!("`{n}` could never be built")),
        VacuityKind::Alias { subject } => (text!("no `{subject}` meets `{n}`'s predicates"), text!("`{n}` has no values")),
        VacuityKind::ClassType { subject } => (text!("no `{subject}` meets the predicates on `{n}`"), text!("no instance could give `{n}` a type")),
    };
    let quoted: Vec<Text> = texts.iter().map(|t| text!("`{t}`")).collect();
    let types = if typed { text!(" for values of these types") } else { text!("") };
    let (label, fix) = match quoted.as_slice() {
        [] => (text!("these conditions can't all hold"), text!("remove or correct one of them")),
        [one] if typed => (text!("{one} can't hold{types}"), text!("remove or correct it")),
        [one] => (text!("{one} can never hold"), text!("remove or correct it")),
        [a, b] => (text!("{a} and {b} can't both hold{types}"), text!("remove or correct one of them")),
        [init @ .., last] => (text!("{} and {last} can't all hold{types}", init.joined(", ")), text!("remove or correct one of them")),
    };
    Diagnostic::error("E0457", message, c.at).with_label(label).with_help(text!("{never}; {fix}"))
}

/// W022 (#633 d): the branches of the program's own used code whose facts
/// contradict each other, by the facts alone.
fn unreachable(e: &Elab, user: &str) -> Vec<Diagnostic> {
    if e.package_of(user) != "." {
        return Vec::new();
    }
    let inside = |a: Span, b: Span| b.start <= a.start && a.end <= b.end;
    let dead: Vec<Span> = e.dead.iter().filter(|(m, _)| m == user).map(|x| x.1).collect();
    let probes: Vec<&Probe> =
        e.probes.iter().filter(|p| p.ob.module == user && !dead.iter().any(|d| inside(p.ob.span, *d))).collect();
    if probes.is_empty() {
        return Vec::new();
    }
    let defs = smt::Defs::default();
    let answers = ask_produced(
        probes.len(),
        |k| {
            // Marked, so a cached answer is never taken for an obligation's.
            let q = smt::Builder::new(e, user).sharing(&defs).query(&e.kept_obligation(&probes[k].ob)).ok();
            q.map(|q| {
                let t = q.facts_only.as_ref().unwrap_or(q.lean_text()).get();
                with_limit(&q.without_lemmas(&t).unwrap_or_else(|| t.into_owned()), PROBE_RLIMIT) + ";; reachable?\n"
            })
        },
        |_, _| {},
    );
    // A branch reached along several paths (an arm under several cases)
    // never runs only if no path reaches it.
    let mut groups: Vec<(Span, ProbeKind, bool, &Probe)> = Vec::new();
    for (p, a) in probes.iter().zip(&answers) {
        let never = matches!(a, Some(Answer::Unsat));
        match groups.iter_mut().find(|g| g.0 == p.ob.span && g.1 == p.kind) {
            Some(g) => g.2 &= never,
            None => groups.push((p.ob.span, p.kind, never, p)),
        }
    }
    let never: Vec<&(Span, ProbeKind, bool, &Probe)> = groups.iter().filter(|g| g.2).collect();
    let mut out = Vec::new();
    for g in &never {
        let (span, kind, _, p) = **g;
        // An arm its types rule out is reported as that.
        if kind == ProbeKind::Arm && never.iter().any(|h| h.1 == ProbeKind::Types && inside(h.0, span)) {
            continue;
        }
        // Inside a branch already reported.
        if never.iter().any(|h| !(h.0 == span && h.1 == kind) && inside(span, h.3.region) && h.3.region != p.region) {
            continue;
        }
        let both = never.iter().any(|h| h.0 == span && h.1 != kind && matches!(h.1, ProbeKind::Then | ProbeKind::Else));
        let src = &p.ob.text;
        let mut d = match kind {
            ProbeKind::Arm => Diagnostic::warning("W022", text!("this arm never runs"), span)
                .with_label(text!("no value that can reach this `match` matches it"))
                .with_help(text!("remove it: a `match` needs no arm for a case that can't occur")),
            ProbeKind::Then | ProbeKind::Else if both => {
                if kind == ProbeKind::Else {
                    continue;
                }
                Diagnostic::warning("W022", text!("this `if` never runs"), span)
                    .with_label(text!("the facts here contradict each other"))
                    .with_help(text!("remove it"))
            }
            ProbeKind::Then => Diagnostic::warning("W022", text!("this condition is always false"), span)
                .with_label(text!("`{src}` can't be true here"))
                .with_help(text!("remove the `if`, keeping its `else` branch")),
            ProbeKind::Else => Diagnostic::warning("W022", text!("this condition is always true"), span)
                .with_label(text!("`{src}` can't be false here"))
                .with_help(text!("remove the `if`, keeping its first branch")),
            ProbeKind::Types => Diagnostic::warning("W022", src.clone(), span).with_label(text!("this case can't occur")),
            ProbeKind::Body => Diagnostic::warning("W022", src.clone(), span).with_label(text!("no call can meet these type equations")),
        };
        let mut before = e.kept_obligation(&p.ob);
        before.facts.truncate(p.before);
        if let Some(n) = facts_note(e, &before) {
            d = d.with_note(n);
        }
        out.push(d);
    }
    out
}

/// The calls in `o`'s goal and facts whose values are known at compile
/// time (`Elab::known_value`) and are numbers: each as the fact `call == n`
/// at `o`'s level. Only the calls `o` has, and only outside binders, where
/// the call is the same term in every case.
fn known_calls(e: &Elab, o: &Obligation) -> Vec<crate::core::Val> {
    use crate::core::{Lit, Prim, Tm, Val};
    fn number(e: &Elab, t: &Tm) -> bool {
        let (h, args) = t.spine();
        let Tm::Def(d) = h else { return false };
        let Some(info) = e.g.defs.get(d.0 as usize) else { return false };
        let empty = crate::core::Env::new();
        let mut ty = crate::core::eval(&e.g, &empty, &info.ty);
        for k in 0..args.len() {
            let Val::Pi(_, _, _, _, c, _) = crate::core::force(&e.g, ty) else { return false };
            ty = crate::core::apply_closure(&e.g, &c, Val::var(usize::MAX / 2 + k));
        }
        e.type_range(&ty).is_some()
    }
    fn collect(e: &Elab, t: &Tm, depth: usize, out: &mut Vec<(Tm, i128)>) {
        if depth == 0 && number(e, t) {
            if let Some(Lit::Num(n)) = e.known_value(t) {
                if !out.iter().any(|(s, _)| crate::core::tm_eq(s, t)) {
                    out.push((t.clone(), n));
                }
                return;
            }
        }
        t.each_sub(|x, d| collect(e, x, depth + d, out));
    }
    // The goal, the facts and the values of the `let`s they use, each
    // once (a chain of `let`s isn't its whole self again at each).
    let mut out = Vec::new();
    for (at, t) in o.held_terms(&e.g, std::iter::once(&o.goal).chain(o.facts.iter())) {
        let mut found = Vec::new();
        collect(e, &t, 0, &mut found);
        let env = (0..at).map(Val::var).collect::<crate::core::Env>();
        // Each fact as stated (`Elab::stated`), its call left a call:
        // computed, it would be `True` wherever the type checker's
        // evaluation computes the call (another module's constant), and
        // tell the prover nothing of a call it can't see into (§7.1).
        let fact = |t: Tm, n: i128| e.stated(|| crate::core::eval(&e.g, &env, &Tm::PrimApp(Prim::Eq, vec![t, Tm::Lit(Lit::Num(n))], crate::core::Pos::NONE)));
        out.extend(found.into_iter().map(|(t, n)| fact(t, n)));
    }
    out
}

/// A fact that is a test of which constructor a value is (what a `do`
/// block's rest knows of its line, §9.2: `match` arms giving `True`, or
/// that a local is one of the arm's fields, every other arm `False`; the
/// arm of a condition's `match` a call is in, `spec_calls`), as the
/// equations it says, joined by `or`: `(som x) == (Som y _)`, each field
/// the local is (`held`: the local holding it, of the arm's that names
/// it) or `_`. `None` for any other fact.
fn pattern_test<S: Scope + ?Sized>(e: &Elab, names: &S, t: &Tm, held: &dyn Fn(&Tm, crate::core::ConId, usize) -> Option<usize>) -> Option<Text> {
    use crate::core::{CaseTm, Prim};
    let wk = &e.g.well_known;
    let is_con = |t: &Tm, c: Option<crate::core::ConId>| matches!(t, Tm::ConApp(k, v) if Some(*k) == c && v.is_empty());
    let (s, ct, tru) = match t {
        Tm::PrimApp(Prim::Eq, xs, _) => match &xs[..] {
            [Tm::Case(s, ct), tru] => (s, ct, tru),
            _ => return None,
        },
        Tm::Case(s, ct) => (s, ct, &Tm::ConApp(wk.true_con?, vec![])),
        _ => return None,
    };
    let ct: &CaseTm = ct;
    if !is_con(tru, wk.true_con) || !ct.lits.iter().all(|(_, b)| is_con(b, wk.false_con)) || ct.default.as_ref().is_some_and(|b| !is_con(b, wk.false_con)) {
        return None;
    }
    // `_` for a field no local is: a name past the context's.
    let blank = [crate::core::Name::from("_")];
    let names = crate::core::Under(names, &blank);
    let lvl = Scope::len(&names);
    let mut arms = Vec::new();
    for (c, n, b) in &ct.branches {
        if is_con(b, wk.false_con) {
            continue;
        }
        // The fields, by position: the local each is, else `_` (level `lvl - 1`).
        let mut fields: Vec<usize> = (0..*n).map(|i| held(s, *c, i).unwrap_or(lvl - 1)).collect();
        match b {
            _ if is_con(b, wk.true_con) => {}
            Tm::PrimApp(Prim::Eq, ys, _) => match &ys[..] {
                [Tm::Var(x), Tm::Var(j)] if *x >= *n && *j < *n => fields[*n - 1 - *j] = lvl - 2 - (*x - *n),
                _ => return None,
            },
            _ => return None,
        }
        // Over the context with `_` in it: one more variable.
        let scrut = crate::core::shift(s, 1, 0);
        // As written: `y :: rest`, its type's parameters not shown.
        let np = e.g.arity_ty(e.g.cons[c.0 as usize].ty);
        let mut args = vec![Tm::Error; np];
        args.extend(fields.into_iter().map(|l| Tm::Var(lvl - 1 - l)));
        let con = Tm::ConApp(*c, args);
        arms.push(crate::core::show_marked(&e.g, &names, &Tm::PrimApp(Prim::Eq, vec![scrut, con], crate::core::Pos::NONE)));
    }
    (!arms.is_empty()).then(|| arms.joined(" or "))
}

/// `t`, a test that a value is one constructor whose fields no condition
/// constrains (`p is Pair _ _`): the value, the constructor and its number
/// of fields.
fn one_test(e: &Elab, t: &Tm) -> Option<(Tm, crate::core::ConId, usize)> {
    let wk = &e.g.well_known;
    let is_con = |t: &Tm, c: Option<crate::core::ConId>| matches!(t, Tm::ConApp(k, v) if Some(*k) == c && v.is_empty());
    let (s, ct) = match t {
        Tm::PrimApp(crate::core::Prim::Eq, xs, _) => match &xs[..] {
            [Tm::Case(s, ct), tru] if is_con(tru, wk.true_con) => (s, ct),
            _ => return None,
        },
        Tm::Case(s, ct) => (s, ct),
        _ => return None,
    };
    let [(c, n, b)] = &ct.branches[..] else { return None };
    (is_con(b, wk.true_con) && ct.lits.is_empty() && ct.default.as_ref().is_none_or(|d| is_con(d, wk.false_con))).then(|| ((**s).clone(), *c, *n))
}

/// The later test of a field no local is (`nested_pattern`): its fact's
/// number, marked taken.
type NestedTest<'a> = dyn Fn(&Tm, crate::core::ConId, usize, &mut Vec<bool>) -> Option<usize> + 'a;

/// The pattern `one_test` of `scrut` tests, over the context with `_` in
/// it (`lvl` locals): each field the local that holds it, the pattern of
/// a later test of it (`nested`), or `_`.
#[allow(clippy::too_many_arguments)]
fn nested_pattern(
    e: &Elab,
    tests: &[Option<(Tm, crate::core::ConId, usize)>],
    scrut: &Tm,
    c: crate::core::ConId,
    n: usize,
    lvl: usize,
    held: &dyn Fn(&Tm, crate::core::ConId, usize) -> Option<usize>,
    nested: &NestedTest,
    taken: &mut Vec<bool>,
) -> Tm {
    let np = e.g.arity_ty(e.g.cons[c.0 as usize].ty);
    let mut args = vec![Tm::Error; np];
    for i in 0..n {
        args.push(match held(scrut, c, i) {
            Some(l) => Tm::Var(lvl - 1 - l),
            None => match nested(scrut, c, i, taken).and_then(|j| tests[j].clone()) {
                Some((s2, c2, n2)) => nested_pattern(e, tests, &s2, c2, n2, lvl, held, nested, taken),
                None => Tm::Var(0),
            },
        });
    }
    Tm::ConApp(c, args)
}

/// The facts in scope, as Checkers source, most recent last.
fn facts_note(e: &Elab, o: &Obligation) -> Option<Text> {
    // Named as the counterexample names them: past the context, the
    // goal's `forall` variables, which hide locals of their names.
    let names = o.scope(&e.g);
    let lvl = names.names.len();
    // `x >= 0` for a `Nat` local restates its type (#609): not shown.
    let implied: Vec<Text> = (0..o.ctx.len())
        .filter(|l| crate::core::is_nat(&e.g, o.ctx.ty(*l)))
        .map(|l| text!("{} >= 0", crate::core::show_marked(&e.g, &names, &Tm::Var(lvl - 1 - l))))
        .collect();
    let mut shown: Vec<Text> = implied.clone();
    // A value a `let` holds is shown as its name: one the program names.
    let holds = o.let_holds_where(&e.g, |l| !l.name.starts_with('$'));
    // A field a local of the program holds (an arm's that names it).
    let held = |s: &Tm, c: crate::core::ConId, i: usize| {
        let field = Tm::Field(Rc::new(s.clone()), c, i, crate::core::Pos::NONE);
        (0..o.ctx.len()).rev().find(|l| {
            let Some(x) = o.ctx.get(*l) else { return false };
            !x.name.starts_with('$') && x.def.as_ref().is_some_and(|v| crate::core::tm_eq(&crate::core::quote(&e.g, lvl, v), &field))
        })
    };
    let facts: Vec<Tm> = o.facts.iter().map(|f| crate::core::quote_held_in(&e.g, lvl, f, &holds)).collect();
    // A test of a field no local is, by a later fact: shown inside the
    // test of the value it is a field of (`p == (y, _, rest)`, a tuple's
    // pairs as one), not as a fact of its own.
    let tests: Vec<Option<(Tm, crate::core::ConId, usize)>> = facts.iter().map(|t| one_test(e, t)).collect();
    let mut taken = vec![false; facts.len()];
    // A copy of a fact at another type says what it says (`free_notes`).
    taken[o.free.copies.0..o.free.copies.1].fill(true);
    // What a type equation says of values: the equation is what the program
    // says.
    for (k, t) in facts.iter().enumerate() {
        taken[k] |= matches!(t, Tm::PrimApp(crate::core::Prim::SameValues, ..));
    }
    for (k, t) in facts.iter().enumerate() {
        if taken[k] {
            continue;
        }
        let nested = |s: &Tm, c: crate::core::ConId, i: usize, taken: &mut Vec<bool>| -> Option<usize> {
            let field = Tm::Field(Rc::new(s.clone()), c, i, crate::core::Pos::NONE);
            let j = (k + 1..facts.len()).find(|j| !taken[*j] && tests[*j].as_ref().is_some_and(|(x, _, _)| crate::core::tm_eq(x, &field)))?;
            taken[j] = true;
            Some(j)
        };
        let s = match &tests[k] {
            Some((scrut, c, n)) => {
                let blank = [crate::core::Name::from("_")];
                let under = crate::core::Under(&names, &blank);
                let pat = nested_pattern(e, &tests, scrut, *c, *n, lvl + 1, &held, &nested, &mut taken);
                crate::core::show_marked(&e.g, &under, &Tm::PrimApp(crate::core::Prim::Eq, vec![crate::core::shift(scrut, 1, 0), pat], crate::core::Pos::NONE))
            }
            None => pattern_test(e, &names, t, &held).unwrap_or_else(|| crate::elab::shown_fact(&e.g, crate::core::show_marked(&e.g, &names, t))),
        };
        // `True` says nothing (a fact about new cowns of different types).
        if !shown.contains(&s) && !s.contains('$') && crate::core::plain(&s) != "True" {
            shown.push(s);
        }
    }
    let shown: Vec<Text> = shown.into_iter().skip(implied.len()).collect();
    if shown.is_empty() {
        return None;
    }
    let n = shown.len();
    let tail: Vec<Text> = shown.into_iter().skip(n.saturating_sub(6)).map(|s| text!("`{s}`")).collect();
    Some(text!("facts in scope{}: {}", if n > 6 { text!(" (last 6)") } else { Text::new() }, tail.joined(", ")))
}

/// At which types each fact with a type nothing fixes is known (§7.2): a
/// fact and a goal that read alike may be at different types.
fn free_notes(e: &Elab, o: &Obligation) -> Vec<Text> {
    let names = o.scope(&e.g);
    let lvl = names.names.len();
    let holds = o.let_holds_where(&e.g, |l| !l.name.starts_with('$'));
    let fact = |k: usize| {
        let t = o.facts.iter().nth(k).map(|f| crate::core::quote_held_in(&e.g, lvl, f, &holds))?;
        Some(crate::elab::shown_fact(&e.g, crate::core::show_marked(&e.g, &names, &t)))
    };
    let mut out = Vec::new();
    for (k, at) in &o.free.at {
        let Some(f) = fact(*k) else { continue };
        let unknowns: std::collections::BTreeSet<u32> = at.iter().flatten().map(|(m, _)| m.0).collect();
        let mut types: Vec<Text> = Vec::new();
        for given in at {
            // `None` for one left free, or given another that nothing fixes.
            let known = |m: u32| {
                let (_, t) = given.iter().find(|(x, _)| x.0 == m)?;
                (!free::has_unsolved(e, t)).then(|| crate::core::show_marked(&e.g, &names, &crate::core::shift(t, lvl - o.ctx.len(), 0)))
            };
            let known: Vec<Option<Text>> = unknowns.iter().map(|m| known(*m)).collect();
            let s = known.iter().map(|t| t.as_ref().map_or_else(|| text!("`_`"), |t| text!("`{t}`"))).collect::<Vec<_>>().joined(" with ");
            if known.iter().any(Option::is_some) && !types.contains(&s) {
                types.push(s);
            }
        }
        let known = match &types[..] {
            [] => text!("no other call here is made at a type it could be"),
            _ => text!("here it is known at {}", crate::elab::and_list(&types)),
        };
        let s = text!("nothing fixes a type in `{f}`, so it may be any type; {known}");
        if !out.contains(&s) {
            out.push(s);
        }
    }
    // One known at one type only, which nothing says: a precondition, or a
    // fact that may rest on one.
    for (k, v) in o.facts.iter().take(o.free.copies.0).enumerate() {
        if o.free.at.iter().any(|(x, _)| *x == k) || !free::has_free_type(e, &crate::core::quote(&e.g, lvl, v)) {
            continue;
        }
        let Some(f) = fact(k) else { continue };
        let s = text!("nothing fixes a type in `{f}`, so it is known at one type, which may be no other type here; write the type to fix it");
        if !out.contains(&s) {
            out.push(s);
        }
    }
    out
}

/// Where `o`'s goal has no variables, and running it can't decide it since
/// that looks at a type nothing fixes: the note saying so, and how to write
/// that type.
fn by_type(e: &Elab, o: &Obligation) -> Option<(Text, Text)> {
    let names = o.scope(&e.g);
    let goal = crate::core::quote(&e.g, names.names.len(), &o.goal);
    if !e.truth_by_type(&goal) {
        return None;
    }
    let note = text!("nothing fixes a type in `{}`, so it must hold whatever that type is, but running it shows or measures a value by that type", crate::elab::first_line(&o.text));
    let help = match free::place(e, &goal) {
        Some((t, x)) => {
            let shown = |t: &Tm| crate::core::show_marked(&e.g, &names, t);
            let the = e.std_named("std.core", "the");
            text!("write the type, with `{the}`: `{the} ({}) ({})`, with a type for `_`", shown(&t), shown(&x))
        }
        None => text!("write the type"),
    };
    Some((note, help))
}

/// `Nat`, as a diagnostic names it (§6 rule 8).
fn nat(e: &Elab) -> Text {
    e.g.well_known.nat.map_or_else(|| wording("Nat"), |d| e.named_def(d))
}

/// The use an obligation about parameters found is of (`Obligation::built`):
/// the type built, if a constructor's, and what those parameters are.
fn built(e: &Elab, o: &Obligation) -> (Text, Vec<Text>) {
    let Some(b) = &o.built else { return Default::default() };
    let names = o.scope(&e.g);
    let l = names.names.len();
    let args: Vec<Tm> = b.args.iter().map(|a| crate::core::zonk_metas(&e.g, l, &crate::core::quote(&e.g, l, a))).collect();
    let shown = |t: &Tm| crate::core::show_marked(&e.g, &names, t);
    let here = b
        .about
        .iter()
        .map(|&k| (local_named(&b.params[k]), shown(&args[k])))
        .filter(|(n, v)| n.plain() != v.plain())
        .map(|(n, v)| text!("`{n}` is `{v}`"))
        .collect();
    let of = b.of.map(|t| shown(&Tm::TyConApp(t, args[..e.g.arity_ty(t)].to_vec())));
    (of.unwrap_or_default(), here)
}

/// What `of` requires, and what the parameters it is about are here.
fn requires(e: &Elab, o: &Obligation, of: &Text, what: Text) -> Text {
    let here = built(e, o).1;
    if here.is_empty() { text!("`{of}` requires {what}") } else { text!("`{of}` requires {what}, and here {}", crate::elab::and_list(&here)) }
}

/// That a parameter is a `want`, as `requires` says it.
fn to_be(o: &Obligation, want: &Text) -> Text {
    match o.built.as_ref().and_then(|b| b.about.first().map(|k| local_named(&b.params[*k]))) {
        Some(p) => text!("`{p}` to be {} `{want}`", article(want)),
        None => text!("{} `{want}`", article(want)),
    }
}

fn headline(e: &Elab, o: &Obligation) -> (Text, Text, Text) {
    // A block's first line: the rest is in a note (`in_full`).
    let o = &Obligation { text: crate::elab::first_line(&o.text), ..o.clone() };
    match &o.kind {
        ObKind::Pre { callee } => (
            text!("cannot prove `{}`, required to call `{callee}`", o.text),
            requires(e, o, callee, text!("`{}`", o.text)),
            text!("make it true before the call, e.g. with an `if` or a `match`, or strengthen this function's precondition"),
        ),
        ObKind::Post { func, .. } => (
            text!("cannot prove `{}`, the postcondition of {}", o.text, crate::elab::shown_fn(func)),
            text!("promised here"),
            text!("make the body establish it in every branch; facts about other functions come from their postconditions, or from a lemma brought in with `have`"),
        ),
        ObKind::Invariant { con } => (
            text!("cannot prove `{}`, required to build `{con}`", o.text),
            requires(e, o, con, text!("`{}`", o.text)),
            text!("check the value before building it, e.g. with an `if`"),
        ),
        ObKind::TypeParams { ty, written } => (
            text!("cannot prove `{}`, required to write the type `{written}`", o.text),
            text!("`{ty}` requires `{}`", o.text),
            text!("give arguments for which it holds, or require it where the type is written: in the function's preconditions, or in a condition on the enclosing type's parameters"),
        ),
        ObKind::PreInside { callee, want } => (
            text!("cannot prove `{}`, required to call `{callee}`", o.text),
            requires(e, o, callee, to_be(o, want)),
            text!("make it true before the call, e.g. with an `if` or a `match`, or strengthen this function's precondition"),
        ),
        ObKind::BuiltParams { ty } | ObKind::BuiltInside { ty, .. } => {
            let (built, _) = built(e, o);
            let what = match &o.kind {
                ObKind::BuiltInside { want, .. } => to_be(o, want),
                _ => text!("`{}`", o.text),
            };
            (
                text!("cannot prove `{}`, required to build {} `{built}`", o.text, article(&built)),
                requires(e, o, ty, what),
                text!("give arguments for which it holds, or make it true first, e.g. with an `if` or a precondition of this function"),
            )
        }
        ObKind::CownInvariant { alias } => (
            text!("cannot prove `{}`, the invariant of a cown holding `{alias}`", o.text),
            text!("the cown's new contents must be a `{alias}`"),
            text!("every behaviour on this cown must hand back a `{alias}`: check the new contents first, e.g. with an `if`"),
        ),
        ObKind::Refined { alias, value } => (
            text!("cannot prove that `{value}` is a `{alias}` (`{}`)", o.text),
            text!("this must be a `{alias}`"),
            text!("make it true first, e.g. with an `if`, or start from a value that is already a `{alias}`"),
        ),
        // Each way, of two that must match (§7.5): what is held, and what
        // is expected, whichever way fails.
        ObKind::Weaken { exact: Some(x), value, sub, sup, .. } => (
            text!("cannot prove that every `{sub}` is {} `{sup}`", article(sup)),
            text!("`{value}` holds `{}` values where exactly `{}` values are expected", x.found, x.expected),
            x.help.clone().unwrap_or_default(),
        ),
        ObKind::Weaken { role: WeakenRole::Param, value, sub, callee, .. } => (
            text!("cannot prove that `{value}` can be called here"),
            match callee {
                Some(c) => text!("`{c}` may call this with any `{sub}`"),
                None => text!("this may be called with any `{sub}`"),
            },
            text!("pass a function that accepts every `{sub}`"),
        ),
        ObKind::Weaken { role: WeakenRole::Result, value, sub, sup, .. } => (
            text!("cannot prove that `{value}` returns {} `{sup}`", article(sup)),
            text!("its result is {} `{sub}`, which must be {} `{sup}`", article(sub), article(sup)),
            text!("pass a function whose result is always {} `{sup}`", article(sup)),
        ),
        ObKind::Weaken { role: WeakenRole::Taken, value, sub, sup, .. } => (
            text!("cannot prove that every `{sub}` is {} `{sup}`", article(sup)),
            text!("`{value}` accepts only `{sup}` values, but any `{sub}` may be given to it here"),
            text!("use one that accepts every `{sub}`"),
        ),
        ObKind::Weaken { role: WeakenRole::Element, value, sub, sup, .. } => (
            text!("cannot prove that every `{sub}` is {} `{sup}`", article(sup)),
            text!("`{value}` holds `{sub}` values where `{sup}` values are expected"),
            text!("give the values the type `{sup}` where they are built, so that each is checked there"),
        ),
        // Two types are equal where each one's values are the other's (§9.3).
        ObKind::TypeEq { why, sub, sup } => (
            text!("cannot prove that every `{sub}` is {} `{sup}`", article(sup)),
            why.clone(),
            Text::new(),
        ),
        ObKind::Measure { func, measure, uneven, .. } => (
            text!("cannot prove that `{func}` terminates: `{measure}` may not get smaller in this call"),
            text!("`decreasing {measure}` must be smaller here than on entry to `{func}`"),
            match uneven {
                Some(u) if u.parts > u.of => text!("make `{measure}` smaller in this call, or give `{func}`'s measure another part, larger than `{}`'s is here", u.callee),
                _ => text!("make sure the recursive call's arguments make the measure smaller, e.g. by checking a bound first"),
            },
        ),
        ObKind::DistinctCowns { first, second, held, caller, unlike } => (
            text!("cannot prove `{}`, required for a `when` to hold its cowns", o.text),
            match (held, unlike) {
                (Some(n), _) => text!("`{second}` is already held here as `{n}`"),
                (None, Some((a, b))) => text!("this `when` holds `{first}`, a `{a}`, and `{second}`, a `{b}`"),
                (None, None) => text!("this `when` holds `{first}` and `{second}`"),
            },
            match (held, caller) {
                (Some(_), _) => text!("a `when` holds each cown once: name `{second}` once"),
                (None, _) if unlike.is_some() => {
                    let (a, b) = unlike.as_ref().unwrap();
                    text!("a `{a}` may be a `{b}`, and `!=` can't compare them: hold cowns whose types differ whatever their type variables are")
                }
                (None, Some(f)) => text!("require it of the caller: add `{}` to `{f}`'s signature", o.text),
                (None, None) => text!("show that they differ where they come from: a precondition such as `{}`, or a cown made here with `cown.new`, which differs from every cown in scope", o.text),
            },
        ),
        ObKind::NatSub => (
            text!("cannot prove that this `{}` subtraction stays at or above zero", nat(e)),
            text!("`-` on `{}` needs the left side to be at least the right", nat(e)),
            text!(
                "check it first (`{}`), or write `{}` for a signed result",
                e.prelude_example("if a >= b then a - b else …", false),
                e.prelude_example("a + (-b)", false)
            ),
        ),
        ObKind::Div => (
            text!("cannot prove that the divisor is not zero"),
            text!("`/` and `%` need a non-zero right side"),
            text!("check the divisor first, e.g. `{}`", e.prelude_example("if d != 0 then n / d else …", false)),
        ),
        ObKind::Index => {
            // `o.text` is `INDEX < len ARRAY`, as written (`len` marked).
            let len = text!(" < {} ", crate::core::std_named(&e.g, e.g.well_known.len, "len"));
            let (i, a) = match o.text.find(&*len) {
                Some(at) => (o.text.part(..at), o.text.part(at + len.len()..)),
                None => (local_named("i"), local_named("src")),
            };
            let a_shown = if a.contains(' ') { text!("({a})") } else { a };
            (
                text!("cannot prove that the index is in bounds (`{}`)", o.text),
                text!("indexing needs `{}`", o.text),
                text!("check the index first, e.g. `if {} then {a_shown}[{i}] else …`", o.text),
            )
        }
        ObKind::Lemma { name } => (
            text!("cannot prove lemma `{name}`"),
            text!("`{}`", o.text),
            text!("add a `proof` block: `match` on a parameter or a call's result for case analysis, and `have` for facts it needs"),
        ),
        ObKind::ClassType { name, given, base: Some(base) } => (
            text!("cannot prove that `{given}` is `{base}`, or a refinement of it, as `{name}` must be"),
            text!("`{}` is `{given}` here", name.part(name.rfind('.').map_or(0, |i| i + 1)..)),
            text!("give `{}` the type `{base}`, or a refinement of it", name.part(name.rfind('.').map_or(0, |i| i + 1)..)),
        ),
        ObKind::ClassType { name, given, base: None } => (
            text!("cannot prove that every `{given}` satisfies `{}`, as `{name}` requires", o.text),
            text!("`{}` is `{given}` here", name.part(name.rfind('.').map_or(0, |i| i + 1)..)),
            text!("give `{}` a type whose values all satisfy it", name.part(name.rfind('.').map_or(0, |i| i + 1)..)),
        ),
        ObKind::Refines { class, member, pre: true, at: Some((x, mine, theirs)), .. } => (
            text!("`{member}` requires more of `{x}` than class `{class}` does"),
            text!("`{mine}` here, `{theirs}` in the class"),
            text!("a call through class `{class}` may pass any `{theirs}`: give `{x}` that type, or a type it implies"),
        ),
        ObKind::Refines { class, member, pre: false, at: Some((x, mine, theirs)), .. } => (
            text!("`{member}`'s result `{x}` doesn't promise what class `{class}`'s does"),
            text!("`{mine}` here, `{theirs}` in the class"),
            text!("give `{x}` the class's type `{theirs}`, or a type implying it"),
        ),
        ObKind::Refines { class, member, pre: true, .. } => (
            text!("`{member}` requires `{}`, which class `{class}` doesn't", o.text),
            text!("not implied by the class's preconditions"),
            text!("a call through class `{class}` needn't establish it: remove it, or check it in the body"),
        ),
        ObKind::Refines { class, member, pre: false, .. } => (
            text!("`{member}` doesn't promise `{}`, which class `{class}` does", o.text),
            text!("`{}` doesn't follow from this signature", o.text),
            text!("promise at least what class `{class}` does: add `{}` to this signature, or a condition implying it", o.text),
        ),
        ObKind::AtAlias { class, inst, alias, base, member, param: Some(p), .. } => (
            text!("`{class}` at `{alias}` runs `{base}`'s instance, whose `{member}` may give `{}` {}", p.name, p.gives),
            text!("`{class}` is used at `{alias}` here"),
            text!(
                "use `{base}` here, with a function that accepts every `{}`; or give `instance {inst}`'s `{member}` a signature in which `{}` is given only {}{}",
                p.accepts,
                p.name,
                p.only,
                p.example.as_ref().map_or_else(Text::new, |e| text!(", such as `{}~{e}`", p.name))
            ),
        ),
        ObKind::AtAlias { class, inst, alias, base, member, call, param: None, inside, whole: Some((wt, wb)) } => {
            // A part checked as one: the instance's signature can promise
            // it by its type, or for a list with `list.all`.
            let formula = (!o.text.is_empty()).then(|| o.text.clone());
            let promise = match &formula {
                Some(f) => text!("`{wt}` in its result, or `{f}` of it"),
                None => text!("`{wt}` in its result"),
            };
            match call {
                Some(c) => (
                    match (inside, &formula) {
                        (false, Some(f)) => text!("cannot prove that `{c}` has type `{wt}` (`{f} {}`)", if c.contains(' ') { text!("({c})") } else { c.clone() }),
                        (false, None) => text!("cannot prove that `{c}` has type `{wt}`"),
                        (true, _) => text!("cannot prove that the `{wb}` inside `{c}` has type `{wt}`"),
                    },
                    text!("`{class}` at `{alias}` runs `{base}`'s instance, and its `{member}` isn't shown to give a `{alias}` here"),
                    text!("use `{base}` here and check the result where a `{alias}` is needed; or promise it in a signature of `instance {inst}`'s `{member}`: {promise}"),
                ),
                None => (
                    if *inside {
                        text!("`{class}` at `{alias}` runs `{base}`'s instance, whose `{member}` isn't shown to give a value of type `{wt}` inside its result")
                    } else {
                        text!("`{class}` at `{alias}` runs `{base}`'s instance, whose `{member}` isn't shown to return a value of type `{wt}`")
                    },
                    text!("`{class}` is used at `{alias}` here, by code that may call `{member}` with any arguments"),
                    text!("use `{base}` here instead of `{alias}`; or promise it, for every argument, in a signature of `instance {inst}`'s `{member}`: {promise}"),
                ),
            }
        }
        ObKind::AtAlias { class, inst, alias, base, member, call: Some(c), param: None, inside, whole: None } => (
            match (inside, o.text.is_empty()) {
                (_, true) => text!("cannot prove that the `{alias}`s inside `{c}` are `{alias}`s"),
                (true, false) => text!("cannot prove `{}` of the `{alias}`s inside `{c}`", o.text),
                (false, false) => text!("cannot prove that `{c}` is a `{alias}` (`{}`)", o.text),
            },
            text!("`{class}` at `{alias}` runs `{base}`'s instance, and its `{member}` isn't shown to give a `{alias}` here"),
            text!("use `{base}` here and check the result where a `{alias}` is needed; or promise it in a signature of `instance {inst}`'s `{member}`"),
        ),
        ObKind::AtAlias { class, inst, alias, base, member, call: None, param: None, whole: None, .. } => (
            if o.text.is_empty() {
                text!("`{class}` at `{alias}` runs `{base}`'s instance, whose `{member}` isn't shown to return `{alias}`s")
            } else {
                text!("`{class}` at `{alias}` runs `{base}`'s instance, whose `{member}` isn't shown to return a `{alias}` (`{}`)", o.text)
            },
            text!("`{class}` is used at `{alias}` here, by code that may call `{member}` with any arguments"),
            text!("use `{base}` here instead of `{alias}`; or promise it, for every argument, in a signature of `instance {inst}`'s `{member}`"),
        ),
        ObKind::KnownResult { call, alias, inside, pres, inst, member } => (
            if *inside {
                text!("cannot prove `{}` of the `{alias}`s inside `{call}`", o.text)
            } else {
                text!("cannot prove that `{call}` is a `{alias}` (`{}`)", o.text)
            },
            if *inside { text!("the class promises `{alias}`s in the result only where {pres}") } else { text!("the class promises a `{alias}` only where {pres}") },
            if *inside {
                text!("make the call meet the class's precondition, or have `instance {inst}`'s `{member}` promise `{alias}`s in its result at these arguments too")
            } else {
                text!("make the call meet the class's precondition, or have `instance {inst}`'s `{member}` promise a `{alias}` at these arguments too")
            },
        ),
        ObKind::Auto => (
            text!("`auto` cannot prove `{}`", o.text),
            text!("the goal here"),
            text!("split into cases with `match`, or add facts with `have`"),
        ),
        ObKind::Proves { proof, proves } => (
            text!("cannot prove `{}` from `{}`", o.text, crate::elab::first_line(&crate::elab::template::unparen(proof))),
            text!("this is a `{}`", crate::elab::first_line(proves)),
            text!("add the facts it needs before it with `have`"),
        ),
        ObKind::Have => (
            text!("cannot prove `have {}`", o.text),
            text!("asserted here"),
            text!("prove it with a lemma, or add the facts it needs first"),
        ),
        ObKind::Uncovered { case, binding } => (
            text!("this {} does not cover {case}", if *binding { text!("pattern") } else { text!("`match`") }),
            text!("not exhaustive"),
            if *binding { wording(crate::elab::BINDING_HELP) } else { uncovered_help(std::slice::from_ref(case)) },
        ),
    }
}

/// What to do about cases a `match` leaves out that may occur.
fn uncovered_help(cases: &[Text]) -> Text {
    match cases {
        [one] if one.len() > 1 && one.starts_with('`') && one.ends_with('`') && !one.contains(" when ") && !one.contains(" for ") => {
            text!("add an arm `{} -> …`, or a catch-all `_ -> …`", one.part(1..one.len() - 1))
        }
        [_] => text!("add an arm for it, or a catch-all `_ -> …`"),
        _ => text!("add arms for these, or a catch-all `_ -> …`"),
    }
}

/// The cases left out of one `match` that may occur, as one error (E0240):
/// the first's diagnostic, its message and help naming them all.
fn merge_uncovered(mut d: Diagnostic, cases: &[Text]) -> Diagnostic {
    if cases.len() > 1 {
        let n = cases.len();
        let list = match n {
            2 => text!("{} or {}", cases[0], cases[1]),
            3 => text!("{}, {} or {}", cases[0], cases[1], cases[2]),
            _ => text!("{}, {}, {} and {} more", cases[0], cases[1], cases[2], n - 3),
        };
        if d.message.starts_with("this pattern") {
            d.message = text!("this pattern does not cover {list}");
        } else {
            d.message = text!("this `match` does not cover {list}");
            d.help = Some(uncovered_help(cases));
        }
    }
    d
}

/// Notes on a call whose measure must be smaller: what brings the call in,
/// and how measures with different numbers of parts compare (§5.3).
fn measure_notes(o: &Obligation) -> Vec<Text> {
    let ObKind::Measure { via, measure, uneven, .. } = &o.kind else { return Vec::new() };
    let parts = |k: usize| if k == 1 { text!("1 part") } else { text!("{k} parts") };
    let uneven = uneven.as_ref().map(|u| {
        text!(
            "`{measure}` has {} and `{}`'s measure, `{}`, has {}: where the parts both have are equal, the measure with fewer parts is the smaller",
            parts(u.of),
            u.callee,
            u.measure,
            parts(u.parts)
        )
    });
    via.iter().cloned().chain(uneven).collect()
}

fn failed(e: &Elab, o: &Obligation, model: Option<Text>) -> Diagnostic {
    let (msg, label, mut help) = headline(e, o);
    use crate::core::{eval, Val};
    // The size gets smaller where the length may not.
    if let Some(by) = &o.by_size {
        let mut sized = o.clone();
        let env: crate::core::Env = o.ctx.iter().enumerate().map(|(l, x)| x.def.cloned().unwrap_or_else(|| Val::var(l))).collect();
        sized.goal = eval(&e.g, &env, &by.0);
        let proved = |t: &smt::Text| matches!(ask(&with_limit(&t.get(), QUICK_RLIMIT)), Answer::Unsat);
        if smt::Builder::new(e, &o.module).query(&sized).is_ok_and(|q| proved(q.lean_text()) || q.leaves_out() && proved(&q.text)) {
            help = text!("`{}` does get smaller here: write `{}`", by.1, text!("decreasing {}", by.1));
        }
    }
    let code = match o.kind {
        ObKind::Uncovered { .. } => "E0240",
        ObKind::Refines { .. } => "E0371",
        ObKind::AtAlias { .. } => "E0456",
        _ => "E0450",
    };
    let mut d = Diagnostic::error(code, msg, o.span).with_label(label).with_notes(in_full(o));
    d = d.with_notes(measure_notes(o));
    if let ObKind::Refines { class, declared, at, .. } = &o.kind {
        d = d.with_secondary_in(declared.0.clone(), declared.1, text!("declared in class `{class}`"));
        if at.is_some() {
            d = d.with_note(text!("it needs `{}`", crate::elab::first_line(&o.text)));
        }
    }
    if let ObKind::ClassType { base: Some(_), .. } = &o.kind {
        d = d.with_note(text!("it needs `{}`", crate::elab::first_line(&o.text)));
    }
    if let ObKind::Weaken { exact, .. } = &o.kind {
        if let Some(x) = exact {
            d = d.with_note(x.note.clone());
        }
        d = d.with_note(text!("it needs `{}`", crate::elab::first_line(&o.text)));
    }
    if let ObKind::Weaken { role: WeakenRole::Element, exact: None, value, sub, .. } = &o.kind {
        d = d.with_note(text!("a refinement inside a type is gained only where every `{sub}` meets it: what is known of the values `{value}` holds doesn't count"));
    }
    if let ObKind::TypeEq { sup, .. } = &o.kind {
        d = d.with_note(text!("two types are equal only if every value of each is a value of the other: {} `{sup}` needs `{}`", article(sup), crate::elab::first_line(&o.text)));
    }
    // Where an inherited predicate comes from (`type Mid = n~Small, …`).
    for n in &o.notes {
        d = d.with_note(n.clone());
    }
    for (m, at, text) in &o.labels {
        d = d.with_secondary_in(m.clone(), *at, text.clone());
    }
    if let ObKind::KnownResult { inst, member, .. } = &o.kind {
        d = d.with_note(text!("this calls `instance {inst}`'s `{member}`, whose signature requires less than the class's and doesn't promise it here"));
    }
    if let Some((m, at)) = returned(o) {
        d = d.with_secondary_in(m, at, text!("the value returned"));
    }
    // Why it fails, whatever the facts: a type to write.
    if let Some((note, help)) = by_type(e, o) {
        return d.with_note(note).with_help(help);
    }
    // A case left out: the facts are the case itself.
    if let Some(n) = facts_note(e, o).filter(|_| !matches!(o.kind, ObKind::Uncovered { .. })) {
        d = d.with_note(n);
        for n in free_notes(e, o) {
            d = d.with_note(n);
        }
    }
    // Sealed functions from other modules (#537): what the prover knows
    // of the first it can't see into, by how its calls are translated (a
    // builtin may be translated exactly).
    let mut sealed = Vec::new();
    // In the goal and the values of the `let`s it uses.
    let terms = o.held_terms(&e.g, [&o.goal]);
    for (_, t) in &terms {
        crate::elab::collect_sealed(t, &e.g, &o.module, &mut sealed);
    }
    sealed.retain(|s| !smt::known(e, &o.module, s.def, s.class_fn).sees_into());
    let names: Vec<crate::core::Name> = o.ctx.iter().map(|l| l.name.clone()).collect();
    // What the prover is given of a function it can't see into.
    let knows = |d, class_fn, whose: Text| match smt::known(e, &o.module, d, class_fn) {
        smt::Known::Postconditions => text!("here the prover knows only {whose} postconditions, the values of its calls known at compile time, and the lemmas you bring in with `have`"),
        _ => text!("{whose} signature promises nothing of its result but its type, so here the prover knows only that, the values of its calls known at compile time, and the lemmas you bring in with `have`"),
    };
    // A class's default another module seals (#338).
    let hidden_default = sealed
        .is_empty()
        .then(|| terms.iter().find_map(|(_, t)| e.hidden_default_in(t)))
        .flatten()
        .filter(|(d, via, _)| !smt::known(e, &o.module, *d, *via).sees_into())
        .map(|(d, via, c)| {
            let n = e.default_named(d, c);
            text!("`{}` at `{}` is the default of class `{}`, sealed in `{}`: {}", n.name, n.at, n.class, module_named(&c.module), knows(d, via, text!("its")))
        });
    let sealed_note = sealed.first().map(|s| {
        let info = &e.g.defs[s.def.0 as usize];
        let (subject, plural, hidden) = e.sealed_subject(&o.module, s, &names);
        // A builtin has no body for the prover to see, wherever it is used.
        let how = if info.body.is_none() { text!("built into") } else { text!("sealed in") };
        if hidden {
            let uses = if plural { text!("use") } else { text!("uses") };
            let how = if info.body.is_none() { text!("built into it") } else { text!("sealed there") };
            text!("{subject} {uses} a private function of `{}`, {how}: {}", module_named(&info.module), knows(s.def, s.class_fn, text!("that function's")))
        } else {
            text!("{subject} is {how} `{}`: {}", module_named(&info.module), knows(s.def, s.class_fn, text!("its")))
        }
    });
    let sealed_note = sealed_note.or(hidden_default);
    match model.filter(|m| !m.is_empty()) {
        // One cown named twice needs no counterexample.
        Some(_) if matches!(&o.kind, ObKind::DistinctCowns { held, unlike, .. } if held.is_some() || unlike.is_some()) => {}
        Some(m) if sealed_note.is_none() => d = d.with_note(text!("counterexample: {m}")),
        _ => {}
    }
    if let Some(n) = sealed_note {
        d = d.with_note(n);
    }
    // A headline with no obvious fix has an empty help.
    if help.is_empty() {
        d
    } else {
        d.with_help(help)
    }
}

/// One obligation outside what the prover handles, or the same one for
/// several values returned, each with its facts.
fn outside(e: &Elab, os: &[&Obligation], why: &smt::Outside) -> Diagnostic {
    let why = why.text();
    let o = os[0];
    let (msg, label, _) = headline(e, o);
    let code = if matches!(o.kind, ObKind::Uncovered { .. }) { "E0240" } else { "E0451" };
    let mut d = Diagnostic::error(code, msg, o.span)
        .with_label(label)
        .with_notes(in_full(o))
        .with_note(text!("this obligation is outside what the prover handles: it involves {why}"));
    d = d.with_notes(measure_notes(o));
    if let [o] = os {
        if let Some((m, at)) = returned(o) {
            d = d.with_secondary_in(m, at, text!("the value returned"));
        }
        d = d.with_notes(facts_note(e, o));
        for (m, at, text) in &o.labels {
            d = d.with_secondary_in(m.clone(), *at, text.clone());
        }
    } else {
        // Each value returned, with its facts.
        for o in os {
            let Some((m, at)) = returned(o) else { continue };
            d = d.with_secondary_in(
                m,
                at,
                match facts_note(e, o) {
                    Some(f) => text!("a value returned; {f}"),
                    None => text!("a value returned"),
                },
            );
        }
    }
    d.with_help(text!("state the fact you need as a lemma and bring it in with `have`"))
}

/// A predicate written on several lines (a `match`), shown in full: the
/// message has only its first line.
fn in_full(o: &Obligation) -> Option<Text> {
    o.text.contains('\n').then(|| {
        let mut body = Vec::new();
        let mut at = 0;
        for l in o.text.lines() {
            body.push(text!("    {}", o.text.part(at..at + l.len())));
            at += l.len() + 1;
        }
        text!("`{}` in full:\n{}", crate::elab::first_line(&o.text), body.joined("\n"))
    })
}

/// Which returned value a postcondition is about: its module and place.
fn returned(o: &Obligation) -> Option<(String, crate::source::Span)> {
    let ObKind::Post { at, .. } = &o.kind else { return None };
    Some((o.module.to_string(), *at))
}

/// Check Z3's counterexample against the facts its query `asked` left out:
/// the `forall` facts in scope (#632), and each array's elements' refinement
/// at every index (#692). The same query with them given to Z3, quantified,
/// first with the model's values fixed. Then, for elements, each array of
/// the query (a local, or what a call or a part of a value is) as long as
/// the model has it, its elements' facts given at each index
/// without a quantifier, and without the postconditions of calls in bodies,
/// which Z3 searches slowly: a model of that, unless with its values fixed
/// it breaks them (as where Z3 gives up on the full query, §7.2). Then the
/// quantified query, free. The first model is the counterexample; without
/// one, the note saying why none is shown.
///
/// A model of the query without the quantified axioms (`weak`, Z3 having
/// given up on the full one, §7.2) is checked in that query: with the
/// axioms, Z3 would give up again. Any other in the full query for a model
/// (`Query::without_lemmas`), whose answers are the full query's. With a
/// counterexample, the query it is a model of.
fn check_model<'a>(o: &Obligation, asked: &smt::Query, weak: bool, new: &dyn Fn() -> smt::Builder<'a>, model: &str) -> Result<(String, String), Text> {
    let why = |broken: bool| {
        if asked.foralls {
            text!(
                "no counterexample: the one Z3 found {} a `forall` in scope, which the prover uses only at values given with `have`",
                if broken { text!("breaks") } else { text!("could not be checked against") }
            )
        } else {
            text!("no counterexample: the one Z3 found holds array elements that are not values of their type, and it found none that are")
        }
    };
    let builder = || {
        let b = new();
        if asked.foralls {
            b.with_foralls()
        } else {
            b
        }
    };
    // A `weak` model is of the text without the quantified axioms, and
    // without the definitions they are lemmas of: those with the facts here
    // are too much for Z3 at once, and `realized` checks them.
    let asked_text = |q: &smt::Query| match (&q.without_axioms, weak) {
        (Some(t), true) => t.get().into_owned(),
        _ => model_text(q, false),
    };
    let b = if asked.elements { builder().with_elements() } else { builder() };
    let Ok(q) = b.query(o) else { return Err(why(false)) };
    let text = with_limit(&asked_text(&q), QUICK_RLIMIT);
    let broken = match ask(&pinned(&text, model)) {
        Answer::Sat(m) => return Ok((m, text)),
        // Broken by a `forall`, unless its elements could be what broke.
        Answer::Unsat => !asked.elements,
        Answer::Unknown(_) => false,
    };
    let lengths = array_lengths(o, &q.element_arrays, new, &asked_text, model);
    if asked.elements && !lengths.is_empty() {
        if let Ok(shaped) = builder().with_lengths(lengths).query(o) {
            let full = with_limit(&asked_text(&shaped), QUICK_RLIMIT);
            // Without the axioms, without those postconditions too.
            let lean = shaped.without_bodies.as_ref().filter(|_| !weak).map(|t| t.get()).map(|t| with_limit(&shaped.without_lemmas(&t).unwrap_or_else(|| t.into_owned()), QUICK_RLIMIT));
            if let Answer::Sat(m) = ask(lean.as_deref().unwrap_or(&full)) {
                if lean.is_none() {
                    return Ok((m, full));
                }
                // As where Z3 gives up on the full query (§7.2): shown
                // unless it breaks those postconditions.
                match ask(&pinned(&full, &m)) {
                    Answer::Sat(m) => return Ok((m, full)),
                    Answer::Unknown(_) => return Ok((m, full)),
                    Answer::Unsat => {}
                }
            }
        }
    }
    match ask(&text) {
        Answer::Sat(m) => Ok((m, text)),
        _ => Err(why(broken)),
    }
}

/// The counterexample `model` gives to `o`, shown; or none, with why, where
/// it is known.
fn counterexample(e: &Elab, user: &str, o: &Obligation, weak: bool, defs: &smt::Defs, mut model: String) -> (Option<Text>, Option<Text>) {
    let mut apart: Vec<String> = Vec::new();
    // Each shape has half the work left: one whose fields go on without end
    // leaves some for the next.
    let mut left = RLIMIT;
    loop {
        let new = || smt::Builder::new(e, user).sharing(defs).with_body_posts().apart_from(&apart);
        let Ok((q, by)) = new().query_shown(o) else { return (None, None) };
        if !apart.is_empty() {
            match ask_within(&model_text(&q, weak), &mut left) {
                Answer::Sat(m) => model = m,
                _ => break,
            }
        }
        // A model of a query without the `forall` facts may break them, and
        // one without every array's elements refined may hold elements no
        // program can build (#692): shown only once checked against them.
        let (m, broken) = checked_model(e, o, &q, &by, weak, &new, model.clone());
        let Some(m) = m else { return (None, broken) };
        if !by.opens {
            return (Some(render_model(e, &m, &q.text.get(), &by, &private_cons(e, user))), broken);
        }
        let mut half = left / 2;
        left -= half;
        let shown = with_fields(e, user, o, weak, &new, (m, q, by), &mut half);
        left += half;
        match shown {
            Ok(t) => return (Some(t), None),
            Err(Some(shape)) => apart.push(shape),
            Err(None) => break,
        }
    }
    (None, Some(text!("no counterexample found: the ones Z3 gave have a field whose type is computed, and it found no value of that type for it, so this may be true though Z3 can't prove it")))
}

/// Z3's answer to `text` with the quick limit, or what is `left` of the
/// work a search may do, less the work it took.
fn ask_within(text: &str, left: &mut u64) -> Answer {
    if *left == 0 {
        return Answer::Unknown("unknown".into());
    }
    let limit = QUICK_RLIMIT.min(*left);
    let out = ask_out(&(with_limit(text, limit) + "(get-info :rlimit)\n"));
    let (out, used) = out.rsplit_once("(:rlimit ").unwrap_or((&out, ""));
    let used = used.trim_end().trim_end_matches(')').parse().unwrap_or(limit);
    *left = left.saturating_sub(used);
    answer(out.to_string())
}

/// The counterexample `m`, a model of its query, shown with the values of its
/// computed fields; or, where none are found, its shape (`Opened::shape`).
///
/// A field whose type is computed is of a sort of its own to Z3 (§7.3), so
/// its value in the model says nothing. Z3 is asked again with the model's
/// constructors, each such field a variable at the type it has there
/// (`Builder::opening`): the values it gives are shown. Those may hold such
/// fields in turn, asked about next: first for values that hold none, so
/// that this ends wherever the facts let it. A type may have no value but
/// ones holding another without end (`Next x : x~T (n + 1)`), so none at all:
/// the search ends when the work it may do (`left`) is done.
#[allow(clippy::too_many_arguments)]
fn with_fields<'a>(e: &Elab, user: &str, o: &Obligation, mut weak: bool, new: &dyn Fn() -> smt::Builder<'a>, m: (String, smt::Query, smt::Shown), left: &mut u64) -> Result<Text, Option<String>> {
    let (mut m, mut q, mut by) = m;
    let mut shape = None;
    loop {
        let mut found = None;
        for plain in [true, false] {
            let new = || new().opening(&m, plain);
            let Ok((q2, by2)) = new().query_shown(o) else { break };
            if by2.opened.new == 0 {
                return Ok(render_model(e, &filled(&m, &by), &q.text.get(), &by, &private_cons(e, user)));
            }
            shape.get_or_insert_with(|| format!("(and true {})", by2.opened.shape.join(" ")));
            // Without the quantified axioms where Z3 gives up on them, as
            // for the first model.
            let mut without = weak;
            let mut answer = ask_within(&model_text(&q2, weak), left);
            if matches!(answer, Answer::Unknown(_)) && !weak && q2.without_axioms.is_some() {
                without = true;
                answer = ask_within(&model_text(&q2, true), left);
            }
            if let Answer::Sat(m) = answer {
                if let (Some(m), _) = checked_model(e, o, &q2, &by2, without, &new, m) {
                    found = Some((m, q2, by2, without));
                    break;
                }
            }
        }
        let Some(f) = found else { return Err(shape) };
        (m, q, by, weak) = f;
    }
}

/// `model` with each computed field (`Opened`) its value: `(field name
/// value)`, whose sort is the one `name` has.
fn filled(model: &str, by: &smt::Shown) -> String {
    fn fill(x: &Sx, by: &smt::Opened, values: &std::collections::HashMap<String, Sx>) -> Sx {
        match x {
            Sx::List(l) => Sx::List(l.iter().map(|x| fill(x, by, values)).collect()),
            Sx::Atom(a) => match by.fields.get(a) {
                Some((v, _)) => Sx::List(vec![Sx::Atom(FIELD.into()), x.clone(), value(v, by, values)]),
                None => values.get(a).cloned().unwrap_or_else(|| x.clone()),
            },
        }
    }
    fn value(v: &str, by: &smt::Opened, values: &std::collections::HashMap<String, Sx>) -> Sx {
        match by.values.iter().find(|(n, _)| n == v).and_then(|(_, t)| parse_sx(t).into_iter().next()) {
            Some(t) => fill(&t, by, values),
            None => values.get(v).cloned().unwrap_or(Sx::Atom(String::new())),
        }
    }
    if by.opened.fields.is_empty() {
        return model.to_string();
    }
    let values = model_values(model).map(|(k, v)| (k, unlet(&v, &[]))).collect();
    let pairs = by.vars.iter().map(|(n, _, _)| Sx::List(vec![Sx::Atom(n.clone()), value(n, &by.opened, &values)])).collect();
    print_sx(&Sx::List(pairs))
}

/// The head of a computed field's value in a model (`filled`).
const FIELD: &str = "field";

/// How long each of `arrays`, terms of `o`'s query, is in `model`: in a
/// model of that query with `model`'s values fixed. Left out: one Z3 gives
/// no value of, as one that isn't a term where it is asked (it has the
/// variable of a `forall`).
fn array_lengths<'a>(o: &Obligation, arrays: &std::collections::BTreeSet<String>, new: &dyn Fn() -> smt::Builder<'a>, asked_text: &dyn Fn(&smt::Query) -> String, model: &str) -> HashMap<String, usize> {
    let Ok(q) = new().query(o) else { return HashMap::new() };
    let text = pinned(&with_limit(&asked_text(&q), QUICK_RLIMIT), model);
    let Some(at) = text.rfind("(check-sat)") else { return HashMap::new() };
    let lengths = |xs: &[&String]| -> Option<HashMap<String, usize>> {
        let terms: String = xs.iter().map(|x| format!(" {x}")).collect();
        let Answer::Sat(m) = ask(&format!("{}(check-sat)\n(get-value ({}))\n", &text[..at], terms.trim_start())) else { return None };
        let Some(Sx::List(pairs)) = parse_sx(&m).into_iter().next() else { return None };
        let long = |p: &Sx| match p {
            Sx::List(kv) => Some(seq_items(&unlet(kv.get(1)?, &[]))?.len()),
            _ => None,
        };
        Some(xs.iter().zip(&pairs).filter_map(|(x, p)| Some((x.to_string(), long(p)?))).collect())
    };
    let all: Vec<&String> = arrays.iter().collect();
    // A term Z3 doesn't know refuses the whole query: then each by itself.
    lengths(&all).unwrap_or_else(|| all.iter().filter_map(|x| lengths(&[*x])).flatten().collect())
}

/// The text of `q` whose models are counterexamples: the full query's
/// (without its lemmas, which a model of the definitions satisfies, and
/// which Z3 can't check one against), or, where that gave none, the one
/// without the quantified axioms (`weak`), with those definitions too.
fn model_text(q: &smt::Query, weak: bool) -> String {
    let t = if weak { q.without_axioms.as_ref().unwrap_or(&q.text).get() } else { q.text.get() };
    q.without_lemmas(&t).unwrap_or_else(|| t.into_owned())
}

/// The counterexample `model` gives, a model of `q` or, if `weak`, of `q`
/// without the quantified axioms; or none, with why, where it is known. It
/// is made to agree with the definitions a `weak` one lacks (`realized`),
/// checked against the facts `q` left out (`check_model`), and its strings
/// made of characters, which Z3 may not have been asked for: only what a
/// program can build is shown.
fn checked_model<'a>(e: &Elab, o: &Obligation, q: &smt::Query, by: &smt::Shown, weak: bool, new: &dyn Fn() -> smt::Builder<'a>, mut model: String) -> (Option<String>, Option<Text>) {
    let built = |m: &str| shape_of(by, m, true).0.iter().all(Stood::is_built);
    let realize = |m: &str| realized(e, q, by, &model_text(q, weak), m);
    let none = |m: &str| {
        Some(if built(m) {
            text!("Z3 gave up (unknown)")
        } else {
            text!("no counterexample found: the only one Z3 gave holds a string no program can build, so this may be true though Z3 can't prove it")
        })
    };
    if weak {
        match realize(&model) {
            Some(m) => model = m,
            None => return (None, none(&model)),
        }
        // Nor may it break what the axioms say, as what a call in a body
        // promises: Z3 answers that for one value where it gave up on all.
        if matches!(ask(&pinned(&with_limit(&model_text(q, false), QUICK_RLIMIT), &model)), Answer::Unsat) {
            return (None, none(&model));
        }
    }
    let mut asked = None;
    if q.foralls || q.elements {
        match check_model(o, q, weak, new, &model) {
            Ok((m, text)) => {
                // Another than the one checked, against those definitions.
                asked = Some((text, weak && !same_values(&m, &model)));
                model = m;
            }
            Err(why) => return (None, Some(why)),
        }
    }
    if asked.as_ref().is_some_and(|a| a.1) || !built(&model) {
        let Some(m) = realize(&model) else { return (None, none(&model)) };
        // Each part of what it must satisfy, asked with its values fixed.
        if asked.is_some_and(|(text, _)| !same_values(&m, &model) && !matches!(ask(&pinned(&text, &m)), Answer::Sat(_))) {
            return (None, none(&model));
        }
        model = m;
    }
    (Some(model), None)
}

/// Whether two models give the variables they show the same values.
fn same_values(a: &str, b: &str) -> bool {
    let values = |m: &str| model_values(m).map(|(k, v)| (k, unlet(&v, &[]))).collect::<Vec<_>>();
    values(a) == values(b)
}

/// A model of `text`, a text of `q` with every definition (`model_text`),
/// from `model`, which may be one of less: without the quantified axioms, a
/// string's length and bytes, and what an array's elements hold, are
/// functions Z3 knows nothing of, so the model gives each value one of its
/// own, not the one it has. Each string in it is made of characters. `None` where Z3 finds no such model.
///
/// The model's values are kept where they agree with the definitions. Else
/// Z3 is asked again for a model of the same shape: first how long each
/// string is, where each character is its own one byte or, failing that, up
/// to four; then, with the definitions, for its characters, which are
/// letters or, failing that, any. Given how long each string and
/// array is, Z3 unfolds the definitions only so far. The other values are the
/// model's or, failing that, any: a number may be a length the model made up.
fn realized(e: &Elab, q: &smt::Query, by: &smt::Shown, text: &str, model: &str) -> Option<String> {
    let text = with_limit(text, QUICK_RLIMIT);
    if shape_of(by, model, true).0.iter().all(Stood::is_built) {
        if let Answer::Sat(m) = ask(&pinned(&text, model)) {
            return Some(m);
        }
    }
    let weak = with_limit(&q.without_axioms.as_ref().unwrap_or(&q.text).get(), QUICK_RLIMIT);
    for values in [true, false] {
        let (consts, pins) = shape_of(by, model, values);
        let given = format!("{}{pins}", declared(e, &consts));
        let strings: Vec<&str> = consts.iter().filter(|c| c.sort == Sort::Str).map(|c| c.name.as_str()).collect();
        for letters in [true, false] {
            let Some(lengths) = string_lengths(&weak, &given, &strings, letters) else { continue };
            let bytes: String = strings.iter().zip(lengths).map(|(s, n)| string_of(s, n, letters)).collect();
            if let Answer::Sat(m) = ask(&with_facts(&text, &format!("{given}{bytes}"))) {
                return Some(m);
            }
            if strings.is_empty() {
                break;
            }
        }
    }
    None
}

/// The shape of `model`'s values (`Shape`), each shown variable's said to
/// be its: the constants in it, and those facts.
fn shape_of(by: &smt::Shown, model: &str, values: bool) -> (Vec<Stood>, String) {
    let mut s = Shape { cons: &by.cons, values, consts: Vec::new() };
    let mut pins = String::new();
    for (k, v) in model_values(model) {
        let var = by.vars.iter().map(|(n, _, s)| (n, s)).chain(by.opened.fields.values().map(|(n, s)| (n, s))).find(|(n, _)| **n == k);
        let Some((_, sort)) = var else { continue };
        if let Some(v) = s.of(&unlet(&v, &[]), sort) {
            pins += &format!("(assert (= {k} {}))\n", print_sx(&v));
        }
    }
    (s.consts, pins)
}

/// A value of a model a constant stands for in its shape (`Shape`).
struct Stood {
    name: String,
    sort: Sort,
    value: Sx,
}

impl Stood {
    /// Whether it is a value a program can build: a string is characters.
    fn is_built(&self) -> bool {
        self.sort != Sort::Str || seq_text(&self.value).is_some()
    }
}

/// The shape of a model's values: each value with a constant for each
/// string in it, for each value of a sort without values to write (a type
/// variable's), and, unless `values`, for each number. Equal strings are
/// one constant, and so are equal values of one such sort.
struct Shape<'a> {
    cons: &'a smt::ConSorts,
    values: bool,
    consts: Vec<Stood>,
}

impl Shape<'_> {
    /// The shape of `x`, of sort `s`; `None` for a value not understood.
    fn of(&mut self, x: &Sx, s: &Sort) -> Option<Sx> {
        let atom = |a: &str| Sx::Atom(a.to_string());
        match s {
            Sort::Str => Some(self.stood(x, s)),
            Sort::Int if !self.values => Some(self.stood(x, s)),
            Sort::Int | Sort::Bool | Sort::Size => Some(x.clone()),
            Sort::Unin(..) => Some(self.stood(x, s)),
            Sort::Seq(el) => {
                let items = seq_items(x)?;
                let mut units = items.iter().map(|i| Some(Sx::List(vec![atom("seq.unit"), self.of(i, el)?]))).collect::<Option<Vec<_>>>()?;
                Some(match units.len() {
                    0 => x.clone(),
                    1 => units.pop()?,
                    _ => Sx::List(std::iter::once(atom("seq.++")).chain(units).collect()),
                })
            }
            Sort::Bag(k) => self.table(x, k, &Sort::Int),
            Sort::Fun(p, r) => self.table(x, p, r),
            Sort::Data(_, sargs) => {
                let head = match x {
                    Sx::List(l) if !matches!(l.first(), Some(Sx::Atom(a)) if a == "as") => l.first()?,
                    _ => x,
                };
                let (con, args) = con_parts(x)?;
                if args.is_empty() {
                    return (!con.contains("!val!")).then(|| x.clone());
                }
                let (_, fields) = self.cons.get(con.trim_matches('|'))?;
                if fields.len() != args.len() {
                    return None;
                }
                let args = fields.iter().zip(args).map(|((_, f), a)| self.of(a, &subst(f, sargs))).collect::<Option<Vec<_>>>()?;
                Some(Sx::List(std::iter::once(head.clone()).chain(args).collect()))
            }
        }
    }

    /// The shape of an array Z3 gives as a table (`array_table`), from
    /// sort `k` to sort `v`.
    fn table(&mut self, x: &Sx, k: &Sort, v: &Sort) -> Option<Sx> {
        match x {
            Sx::List(l) if l.len() == 4 && matches!(&l[0], Sx::Atom(a) if a == "store") => {
                Some(Sx::List(vec![l[0].clone(), self.table(&l[1], k, v)?, self.of(&l[2], k)?, self.of(&l[3], v)?]))
            }
            Sx::List(l) if l.len() == 2 && is_const(&l[0]) => Some(Sx::List(vec![l[0].clone(), self.of(&l[1], v)?])),
            _ => None,
        }
    }

    /// The constant that stands for `x`, of sort `s`: a number's is its own,
    /// as two equal numbers may be so by chance.
    fn stood(&mut self, x: &Sx, s: &Sort) -> Sx {
        let known = self.consts.iter().find(|c| *s != Sort::Int && c.sort == *s && c.value == *x);
        let name = known.map(|c| c.name.clone()).unwrap_or_else(|| {
            let name = format!("|stood!{}|", self.consts.len());
            self.consts.push(Stood { name: name.clone(), sort: s.clone(), value: x.clone() });
            name
        });
        Sx::Atom(name)
    }
}

/// The constructor a model's value is built with, `C` or `(as C sort)`, and
/// its fields.
fn con_parts(x: &Sx) -> Option<(&str, &[Sx])> {
    let (head, args) = match x {
        Sx::List(l) if !matches!(l.first(), Some(Sx::Atom(a)) if a == "as") => (l.first()?, &l[1..]),
        _ => (x, &[][..]),
    };
    match head {
        Sx::Atom(c) => Some((c, args)),
        Sx::List(l) => match l.get(1)? {
            Sx::Atom(c) => Some((c, args)),
            _ => None,
        },
    }
}

/// The declarations of `consts`: those of one sort differ, but for numbers.
fn declared(e: &Elab, consts: &[Stood]) -> String {
    let mut out: String = consts.iter().map(|c| format!("(declare-const {} {})\n", c.name, c.sort.render(e))).collect();
    for (k, c) in consts.iter().enumerate().filter(|(_, c)| c.sort != Sort::Int) {
        if consts[..k].iter().any(|d| d.sort == c.sort) {
            continue;
        }
        let same: Vec<&str> = consts[k..].iter().filter(|d| d.sort == c.sort).map(|d| d.name.as_str()).collect();
        if same.len() > 1 {
            out += &format!("(assert (distinct {}))\n", same.join(" "));
        }
    }
    out
}

/// Query `text` with `facts` too.
fn with_facts(text: &str, facts: &str) -> String {
    let Some(at) = text.rfind("(check-sat)") else { return text.to_string() };
    format!("{}{facts}{}", &text[..at], &text[at..])
}

/// How many characters each of `strings` has in a model of `text`, a query
/// without the quantified axioms, with `given`: each its own one byte
/// (`letters`), or one to four.
fn string_lengths(text: &str, given: &str, strings: &[&str], letters: bool) -> Option<Vec<usize>> {
    let bytes = smt::BYTES;
    if strings.is_empty() {
        return Some(Vec::new());
    }
    let mut facts = given.to_string();
    if text.contains(&format!("(declare-fun {} ", smt::CHARS)) {
        facts += &strings.iter().map(|s| format!("(assert (= ({} {s}) (seq.len {s})))\n", smt::CHARS)).collect::<String>();
    }
    if text.contains(&format!("(declare-fun {bytes} ")) {
        for s in strings {
            facts += &if letters {
                format!("(assert (= ({bytes} {s}) {s}))\n")
            } else {
                format!("(assert (<= (seq.len {s}) (seq.len ({bytes} {s})) (* 4 (seq.len {s}))))\n")
            };
        }
    }
    let text = with_facts(text, &facts);
    let at = text.rfind("(check-sat)")?;
    let lengths: String = strings.iter().map(|s| format!(" (seq.len {s})")).collect();
    let Answer::Sat(m) = ask(&format!("{}(check-sat)\n(get-value ({}))\n", &text[..at], lengths.trim_start())) else { return None };
    let Some(Sx::List(pairs)) = parse_sx(&m).into_iter().next() else { return None };
    pairs
        .iter()
        .map(|p| match p {
            Sx::List(kv) => match kv.get(1)? {
                Sx::Atom(n) => n.parse().ok(),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

/// That string `s` is `n` characters, each a constant of its own: `letters`,
/// or any scalar values.
fn string_of(s: &str, n: usize, letters: bool) -> String {
    let c = |i: usize| format!("|{}.{i}|", s.trim_matches('|'));
    let mut out: String = (0..n).map(|i| format!("(declare-const {} Int)\n", c(i))).collect();
    let units: Vec<String> = (0..n).map(|i| format!("(seq.unit {})", c(i))).collect();
    out += &match &units[..] {
        [] => format!("(assert (= {s} (as seq.empty (Seq Int))))\n"),
        [u] => format!("(assert (= {s} {u}))\n"),
        _ => format!("(assert (= {s} (seq.++ {})))\n", units.join(" ")),
    };
    for c in (0..n).map(c) {
        out += &if letters { format!("(assert (<= 97 {c} 122))\n") } else { format!("(assert (or (<= 0 {c} 55295) (<= 57344 {c} 1114111)))\n") };
    }
    out
}

/// The (name, value) pairs of a model.
fn model_values(model: &str) -> impl Iterator<Item = (String, Sx)> {
    let pairs = match parse_sx(model).into_iter().next() {
        Some(Sx::List(pairs)) => pairs,
        _ => Vec::new(),
    };
    pairs.into_iter().filter_map(|p| match p {
        Sx::List(kv) => match (kv.first(), kv.get(1)) {
            (Some(Sx::Atom(k)), Some(v)) => Some((k.clone(), v.clone())),
            _ => None,
        },
        _ => None,
    })
}

/// Query `text` with the values of `model` fixed.
fn pinned(text: &str, model: &str) -> String {
    let Some(at) = text.rfind("(check-sat)") else { return text.to_string() };
    let mut pins = String::new();
    for (k, v) in model_values(model) {
        let v = print_sx(&v);
        // Values of abstract sorts (`a#0!val!0`) and Z3's own functions
        // (`k!0`) can't be written in a query.
        if !v.contains('!') {
            pins += &format!("(assert (= {k} {v}))\n");
        }
    }
    format!("{}{pins}{}", &text[..at], &text[at..])
}

fn print_sx(x: &Sx) -> String {
    match x {
        Sx::Atom(a) => a.clone(),
        Sx::List(items) => format!("({})", items.iter().map(print_sx).collect::<Vec<_>>().join(" ")),
    }
}

// ── counterexamples ─────────────────────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
enum Sx {
    Atom(String),
    List(Vec<Sx>),
}

fn parse_sx(s: &str) -> Vec<Sx> {
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    while i < chars.len() {
        if let Some(x) = parse_one(&chars, &mut i) {
            out.push(x);
        } else {
            break;
        }
    }
    out
}

fn parse_one(c: &[char], i: &mut usize) -> Option<Sx> {
    while *i < c.len() && c[*i].is_whitespace() {
        *i += 1;
    }
    if *i >= c.len() {
        return None;
    }
    match c[*i] {
        '(' => {
            *i += 1;
            let mut items = Vec::new();
            loop {
                while *i < c.len() && c[*i].is_whitespace() {
                    *i += 1;
                }
                if *i >= c.len() {
                    return Some(Sx::List(items));
                }
                if c[*i] == ')' {
                    *i += 1;
                    return Some(Sx::List(items));
                }
                items.push(parse_one(c, i)?);
            }
        }
        ')' => {
            *i += 1;
            None
        }
        '|' => {
            let start = *i;
            *i += 1;
            while *i < c.len() && c[*i] != '|' {
                *i += 1;
            }
            *i += 1;
            Some(Sx::Atom(c[start..(*i).min(c.len())].iter().collect()))
        }
        '"' => {
            let start = *i;
            *i += 1;
            while *i < c.len() {
                if c[*i] == '"' {
                    if c.get(*i + 1) == Some(&'"') {
                        *i += 2;
                        continue;
                    }
                    break;
                }
                *i += 1;
            }
            *i += 1;
            Some(Sx::Atom(c[start..(*i).min(c.len())].iter().collect()))
        }
        _ => {
            let start = *i;
            while *i < c.len() && !c[*i].is_whitespace() && c[*i] != '(' && c[*i] != ')' {
                *i += 1;
            }
            Some(Sx::Atom(c[start..*i].iter().collect()))
        }
    }
}

/// What a counterexample's values are made into terms by: the program's
/// declarations, the constructors in `hide` (another package's private
/// ones, §6 rule 9), each constructor's fields' sorts (`smt::Shown`),
/// and `std.collection.array`'s `from` where it is loaded, which an array is shown
/// built with, from a list.
struct Shown<'a> {
    e: &'a Elab,
    g: &'a crate::core::Globals,
    hide: &'a HashSet<String>,
    cons: &'a smt::ConSorts,
    opened: &'a smt::Opened,
    from: Option<crate::core::DefId>,
    /// `not`, which a negation Z3 writes is shown with.
    not: Option<crate::core::DefId>,
    /// The query's sorts' declarations, which a term of the model is
    /// simplified under.
    decls: String,
    /// `std.collection.bag`'s `empty` and `add`, which a bag held in a
    /// bag's value is made with to order it (`in_value_order`).
    bag_of: Option<(crate::core::DefId, crate::core::DefId)>,
    /// What orders a bag's values, made when a bag has two.
    ev: std::cell::RefCell<Option<crate::native::eval::Evaluator<'a>>>,
}

impl<'a> Shown<'a> {
    /// `entries`, values with how many times each is in a bag, in value
    /// order (§13.2): the runtime's own (`ops::order`), of the values as
    /// compiled code makes them, so a counterexample's bag is in the order
    /// `debug` shows it in. In the model's order where a value can't be
    /// made (one no program builds).
    fn in_value_order(&self, mut entries: Vec<(Tm, usize)>) -> Vec<(Tm, usize)> {
        use crate::core::Shown as S;
        if entries.len() < 2 {
            return entries;
        }
        // A bag held in a value is its values added to the empty bag; a
        // value no program builds can't be made.
        fn made(t: &Tm, bag_of: Option<(crate::core::DefId, crate::core::DefId)>) -> Option<Tm> {
            match t {
                Tm::Shown(S::Bag(xs)) => {
                    let (empty, add) = bag_of?;
                    let mut b = Tm::Def(empty);
                    for x in xs.iter().rev() {
                        let x = made(x, bag_of)?;
                        let app = |f: Tm, a: Tm| Tm::App(Rc::new(f), Rc::new(a), crate::core::Icit::Expl, crate::core::Mult::Many, crate::core::Pos::NONE);
                        b = app(app(Tm::Def(add), x), b);
                    }
                    Some(b)
                }
                Tm::Shown(_) | Tm::PrimApp(crate::core::Prim::Builtin(_), _, _) => None,
                _ => {
                    let mut ok = true;
                    let r = t.map_sub(|x, _| match made(x, bag_of) {
                        Some(y) => y,
                        None => {
                            ok = false;
                            Tm::Error
                        }
                    });
                    ok.then_some(r)
                }
            }
        }
        let Some(list) = entries.iter().map(|(t, _)| made(t, self.bag_of)).collect::<Option<Vec<_>>>().and_then(|xs| self.list(xs)) else {
            return entries;
        };
        let mut ev = self.ev.borrow_mut();
        let ev = ev.get_or_insert_with(|| crate::native::eval::Evaluator::new(self.g));
        let Ok(v) = ev.eval(&list) else { return entries };
        let order = ev.within_program(|| {
            let mut words = Vec::new();
            let mut l = v;
            while words.len() < entries.len() && checkers_rt::word::is_ptr(l) {
                words.push(checkers_rt::word::field(l, 0));
                l = checkers_rt::word::field(l, 1);
            }
            let mut ix: Vec<usize> = (0..words.len()).collect();
            let mut ok = words.len() == entries.len();
            ix.sort_by(|&a, &b| {
                checkers_rt::ops::order(words[a], words[b]).unwrap_or_else(|_| {
                    ok = false;
                    std::cmp::Ordering::Equal
                })
            });
            ok.then_some(ix)
        });
        ev.release(v);
        let Some(order) = order else { return entries };
        let mut taken: Vec<Option<(Tm, usize)>> = entries.drain(..).map(Some).collect();
        order.into_iter().filter_map(|k| taken[k].take()).collect()
    }

    /// `x`, a term over `ARG` of sort `p`, as Z3's simplifier writes it;
    /// `None` where Z3 can't read it (a value of an abstract sort, say).
    fn simplify(&self, x: &Sx, p: &Sort) -> Option<Sx> {
        let script = format!("{}(declare-const {ARG} {})\n(simplify {})\n", self.decls, p.render(self.e), print_sx(x));
        let out = run_z3(&script);
        if rejection(&out).is_some() {
            return None;
        }
        parse_sx(&out).into_iter().next()
    }

    /// An array of `items`: `array.from [a, b]`, named as the module
    /// refers to it; where `std.collection.array` isn't loaded, by its full name,
    /// `std.collection.array.from [a, b]`.
    fn array(&self, items: Vec<Tm>) -> Option<Tm> {
        let list = self.list(items)?;
        Some(match self.from {
            Some(f) => Tm::App(Rc::new(Tm::Def(f)), Rc::new(list), crate::core::Icit::Expl, crate::core::Mult::Many, crate::core::Pos::NONE),
            None => Tm::PrimApp(crate::core::Prim::Builtin(Rc::from("std.collection.array.from")), vec![list], crate::core::Pos::NONE),
        })
    }

    /// A list of `items`.
    fn list(&self, items: Vec<Tm>) -> Option<Tm> {
        let (cons, nil) = (self.g.well_known.cons?, self.g.well_known.nil?);
        let np = self.g.arity_ty(self.g.cons[cons.0 as usize].ty);
        let mut t = Tm::ConApp(nil, vec![Tm::Error; np]);
        for x in items.into_iter().rev() {
            let mut args = vec![Tm::Error; np];
            args.extend([x, t]);
            t = Tm::ConApp(cons, args);
        }
        Some(t)
    }

    /// A string's characters (§7.3) as a literal; `…` where they are none a
    /// program can build.
    fn text(x: &Sx) -> Tm {
        match seq_text(x) {
            Some(t) => Tm::Lit(Lit::Str(Rc::from(t))),
            None => Tm::Shown(crate::core::Shown::Elided),
        }
    }
}

/// `s` with its datatype's parameters `T0`, `T1`, … (`smt::Shown`)
/// replaced by `args`.
fn subst(s: &Sort, args: &[Sort]) -> Sort {
    let all = |xs: &[Sort]| xs.iter().map(|x| subst(x, args)).collect();
    match s {
        Sort::Unin(n, xs) if xs.is_empty() => match n.strip_prefix('T').and_then(|k| k.parse::<usize>().ok()).and_then(|k| args.get(k)) {
            Some(a) => a.clone(),
            None => s.clone(),
        },
        Sort::Unin(n, xs) => Sort::Unin(n.clone(), all(xs)),
        Sort::Int | Sort::Bool | Sort::Str | Sort::Size => s.clone(),
        Sort::Seq(x) => Sort::Seq(Box::new(subst(x, args))),
        Sort::Bag(x) => Sort::Bag(Box::new(subst(x, args))),
        Sort::Data(t, xs) => Sort::Data(*t, all(xs)),
        Sort::Fun(p, r) => Sort::Fun(Box::new(subst(p, args)), Box::new(subst(r, args))),
    }
}

/// A constructor's name without the sorts it is at, which a nested type's
/// ends in (`Cons<Int>`, §7.3).
fn at_any_sorts(con: &str) -> &str {
    con.split_once('<').map_or(con, |(c, _)| c)
}

/// Whether `con`, an SMT symbol, is a datatype's stand-in base constructor
/// (`smt::base_sym`): no value a program can build.
fn is_base(con: &str) -> bool {
    at_any_sorts(con.trim_matches('|')).ends_with("#base")
}

/// A value in a model, of sort `s` where that is known, as a term the
/// compiler shows as it shows any value (`core::show_marked`): a function
/// is `<function>` (§11), a value no program builds `…`, and a value of
/// another package's private constructor is that constructor alone, which
/// filing the diagnostic shows as `…` (§6 rule 9). `None` for a value
/// that says nothing (of an abstract type), or one not understood.
fn model_value(x: &Sx, s: Option<&Sort>, m: &Shown) -> Option<Tm> {
    use crate::core::Shown as S;
    // A computed field, at the sort its type has there (`filled`).
    if let Sx::List(l) = x {
        if let [Sx::Atom(h), Sx::Atom(f), v] = &l[..] {
            if let (true, Some((_, s))) = (h == FIELD, m.opened.fields.get(f)) {
                return model_value(v, Some(s), m);
            }
        }
    }
    match s {
        // A function giving only a stand-in (from an empty type) is no
        // function a program has.
        Some(Sort::Fun(..)) => {
            let empty = matches!(x, Sx::List(l) if l.len() == 2 && is_const(&l[0]) && matches!(model_value(&l[1], None, m), Some(Tm::Shown(S::Elided))));
            return Some(if empty { Tm::Shown(S::Elided) } else { model_fun(x, s?, 0, m) });
        }
        // A sequence of anything but integers is an array (#624); one of
        // integers may be bytes, a string or an array.
        Some(Sort::Seq(e)) if **e != Sort::Int => {
            let items = seq_items(x)?;
            return m.array(items.iter().map(|x| model_value(x, Some(e), m)).collect::<Option<_>>()?);
        }
        Some(Sort::Str) => return Some(Shown::text(x)),
        Some(Sort::Bag(e)) => return model_bag(x, e, m),
        Some(Sort::Size) => return Some(Tm::Shown(S::Size)),
        _ => {}
    }
    // A byte sequence.
    if let Some(b) = seq_bytes(x) {
        return Some(Tm::Lit(Lit::Bytes(Rc::from(b))));
    }
    match x {
        // Elements past a byte: no value a program builds.
        Sx::List(l) if matches!(l.first(), Some(Sx::Atom(h)) if h == "seq.unit" || h == "seq.++") => Some(Tm::Shown(S::Elided)),
        Sx::Atom(a) => match a.as_str() {
            "true" => Some(Tm::ConApp(m.g.well_known.true_con?, vec![])),
            "false" => Some(Tm::ConApp(m.g.well_known.false_con?, vec![])),
            a if a.starts_with('"') => Some(Tm::Lit(Lit::Str(Rc::from(a.strip_prefix('"')?.strip_suffix('"')?.replace("\"\"", "\""))))),
            a if a.starts_with(|c: char| c.is_ascii_digit()) => number(a),
            a => model_con(a, &[], s, m),
        },
        Sx::List(items) => match items.first()? {
            Sx::Atom(h) if h == "-" && items.len() == 2 => match model_value(&items[1], s, m)? {
                Tm::Lit(Lit::Num(n)) => Some(Tm::Lit(Lit::Num(-n))),
                Tm::Lit(Lit::Big(n)) => Some(Tm::Lit(Lit::Big(Rc::new(-(*n).clone())))),
                _ => None,
            },
            // `(as C sort)`: a constructor without fields.
            Sx::Atom(h) if h == "as" => match items.get(1)? {
                Sx::Atom(c) => model_con(c, &[], s, m),
                _ => None,
            },
            Sx::Atom(h) => model_con(h, &items[1..], s, m),
            // `((as C sort) fields…)`.
            Sx::List(l) if matches!(l.first(), Some(Sx::Atom(a)) if a == "as") => match l.get(1)? {
                Sx::Atom(c) => model_con(c, &items[1..], s, m),
                _ => None,
            },
            _ => None,
        },
    }
}

/// Whether `h` is Z3's constant array's head, `(as const (Array …))`.
fn is_const(h: &Sx) -> bool {
    matches!(h, Sx::List(h) if matches!(h.first(), Some(Sx::Atom(a)) if a == "as") && matches!(h.get(1), Some(Sx::Atom(c)) if c == "const"))
}

/// A function of sort `s` in a model, under `depth` lambdas: the lambda
/// its table is (§7.2), one value for every argument but those given their
/// own, as Z3's simplifier writes it (`Shown::simplify`):
/// `(store (store ((as const (Array Int Int)) 7) 1 5) 2 5)` is
/// `\x -> if x == 1 or x == 2 then 5 else 7`; or `<function>` where the
/// model gives no table.
fn model_fun(x: &Sx, s: &Sort, depth: usize, m: &Shown) -> Tm {
    use crate::core::{Icit, Mult, Shown as S};
    let table = || -> Option<Tm> {
        let Sort::Fun(p, r) = s else { return None };
        let (default, stored) = array_table(x)?;
        // Its keys differ, so their order is free: those of one value
        // together, which Z3 joins into one test.
        let mut grouped: Vec<(&Sx, &Sx)> = Vec::with_capacity(stored.len());
        for &(_, v) in &stored {
            if !grouped.iter().any(|(_, w)| *w == v) {
                grouped.extend(stored.iter().filter(|(_, w)| *w == v));
            }
        }
        let stored = grouped;
        // The table as one term over the argument: Z3 doesn't simplify a
        // `select` from a `store`, but does an `ite`.
        let atom = |a: &str| Sx::Atom(a.to_string());
        let mut ite = default.clone();
        for (k, v) in stored.into_iter().rev() {
            let test = Sx::List(vec![atom("="), atom(ARG), k.clone()]);
            ite = Sx::List(vec![atom("ite"), test, v.clone(), ite]);
        }
        let body = m.simplify(&ite, p).and_then(|t| model_body(&t, Some(r), p, depth, m)).or_else(|| model_body(&ite, Some(r), p, depth, m))?;
        // Its parameters named `x`, `y`, `z`, `w`, `x1`, … in order (§11).
        let name = ["x", "y", "z", "w"].get(depth).map_or_else(|| format!("x{}", depth - 3), |n| n.to_string());
        Some(Tm::Lam(crate::core::Name::from(name), Mult::Many, Icit::Expl, Rc::new(body)))
    };
    table().unwrap_or(Tm::Shown(S::Function))
}

/// An array in a model as its table: the value at every index but those
/// stored, and each stored index with its value, the last stored first
/// (the one that holds), each index once.
fn array_table(x: &Sx) -> Option<(&Sx, Vec<(&Sx, &Sx)>)> {
    let mut stored: Vec<(&Sx, &Sx)> = Vec::new();
    let mut t = x;
    loop {
        match t {
            Sx::List(l) if l.len() == 4 && matches!(&l[0], Sx::Atom(a) if a == "store") => {
                if !stored.iter().any(|(k, _)| *k == &l[2]) {
                    stored.push((&l[2], &l[3]));
                }
                t = &l[1];
            }
            Sx::List(l) if l.len() == 2 && is_const(&l[0]) => return Some((&l[1], stored)),
            _ => return None,
        }
    }
}

/// A bag in a model, of elements of sort `e` (its table counts each
/// value, §7.3): its values in value order, each as many times as it is
/// there (§11, `<Bag {1, 3, 3}>`). A table that counts infinitely many
/// values, or one a negative number of times, is no value a program
/// builds: `…`.
fn model_bag(x: &Sx, e: &Sort, m: &Shown) -> Option<Tm> {
    use crate::core::Shown as S;
    let (default, stored) = array_table(x)?;
    let count = |c: &Sx| match model_value(c, Some(&Sort::Int), m) {
        Some(Tm::Lit(Lit::Num(n))) => Some(n),
        _ => None,
    };
    if count(default)? != 0 {
        return Some(Tm::Shown(S::Elided));
    }
    let mut entries: Vec<(Tm, usize)> = Vec::new();
    for (k, c) in stored {
        let Ok(c) = usize::try_from(count(c)?) else { return Some(Tm::Shown(S::Elided)) };
        if c > 0 {
            entries.push((model_value(k, Some(e), m)?, c));
        }
    }
    let entries = m.in_value_order(entries);
    Some(Tm::Shown(S::Bag(entries.into_iter().flat_map(|(v, c)| std::iter::repeat_n(v, c)).collect())))
}

/// The SMT name of a function table's argument, in `model_fun`'s term:
/// no symbol of a query is written so (`smt::sym` quotes each).
const ARG: &str = "arg!";

/// A function table's body, of sort `r`, as `model_fun` makes it and Z3's
/// simplifier writes it: Boolean and arithmetic operations over its
/// argument `ARG` (of sort `p`, the lambda's variable) and the model's
/// values, where a function's values are tables of their own, under one
/// more lambda. `None` for a form not understood.
fn model_body(x: &Sx, r: Option<&Sort>, p: &Sort, depth: usize, m: &Shown) -> Option<Tm> {
    use crate::core::{CaseTm, Prim};
    let (yes, no) = (m.g.well_known.true_con?, m.g.well_known.false_con?);
    let bool_sort = Some(&Sort::Bool);
    // `if c then a else b`, as `and` and `or` are too.
    let ite = |c: Tm, a: Tm, b: Tm| {
        let arms = CaseTm { branches: vec![(no, 0, b), (yes, 0, a)], lits: Vec::new(), default: None, moot: Vec::new(), arms: Vec::new(), names: Default::default() };
        Tm::Case(Rc::new(c), Rc::new(arms))
    };
    let lit = |c| Tm::ConApp(c, vec![]);
    // An operand of a comparison: of the argument's sort where the other
    // side is the argument.
    let operands = |xs: &[Sx]| -> Option<Vec<Tm>> {
        let s = xs.iter().any(|x| matches!(x, Sx::Atom(a) if a == ARG)).then_some(p);
        xs.iter().map(|x| model_body(x, s, p, depth, m)).collect()
    };
    match x {
        Sx::Atom(a) if a == ARG => return Some(Tm::Var(0)),
        Sx::List(l) => {
            if let Some(Sx::Atom(h)) = l.first() {
                let args = &l[1..];
                let all = |s: Option<&Sort>| args.iter().map(|x| model_body(x, s, p, depth, m)).collect::<Option<Vec<_>>>();
                let fold = |xs: Vec<Tm>, f: &dyn Fn(Tm, Tm) -> Tm| xs.into_iter().rev().reduce(|acc, x| f(x, acc));
                match (h.as_str(), args.len()) {
                    ("ite", 3) => {
                        let c = model_body(&args[0], bool_sort, p, depth, m)?;
                        return Some(ite(c, model_body(&args[1], r, p, depth, m)?, model_body(&args[2], r, p, depth, m)?));
                    }
                    ("not", 1) => {
                        // `a != b` where Z3 says `(not (= a b))`.
                        if let Sx::List(e) = &args[0] {
                            if matches!(e.first(), Some(Sx::Atom(q)) if q == "=") && e.len() == 3 {
                                return Some(Tm::PrimApp(Prim::Ne, operands(&e[1..])?, crate::core::Pos::NONE));
                            }
                        }
                        let a = model_body(&args[0], bool_sort, p, depth, m)?;
                        return Some(match m.not {
                            Some(not) => Tm::App(Rc::new(Tm::Def(not)), Rc::new(a), crate::core::Icit::Expl, crate::core::Mult::Many, crate::core::Pos::NONE),
                            None => ite(a, lit(no), lit(yes)),
                        });
                    }
                    ("and", n) if n > 0 => return fold(all(bool_sort)?, &|a, b| ite(a, b, lit(no))),
                    ("or", n) if n > 0 => return fold(all(bool_sort)?, &|a, b| ite(a, lit(yes), b)),
                    ("=>", 2) => {
                        let xs = all(bool_sort)?;
                        let [a, b] = <[Tm; 2]>::try_from(xs).ok()?;
                        return Some(ite(a, b, lit(yes)));
                    }
                    // Every pair of operands differs.
                    ("distinct", n) if n > 1 => {
                        let mut pairs = Vec::new();
                        for i in 0..n {
                            for j in i + 1..n {
                                pairs.push(Tm::PrimApp(Prim::Ne, operands(&[args[i].clone(), args[j].clone()])?, crate::core::Pos::NONE));
                            }
                        }
                        return fold(pairs, &|a, b| ite(a, b, lit(no)));
                    }
                    ("=", n) if n > 1 => {
                        let xs = operands(args)?;
                        let eqs = xs.windows(2).map(|w| Tm::PrimApp(Prim::Eq, w.to_vec(), crate::core::Pos::NONE)).collect();
                        return fold(eqs, &|a, b| ite(a, b, lit(no)));
                    }
                    ("<" | "<=" | ">" | ">=", 2) => {
                        let op = match h.as_str() {
                            "<" => Prim::Lt,
                            "<=" => Prim::Le,
                            ">" => Prim::Gt,
                            _ => Prim::Ge,
                        };
                        return Some(Tm::PrimApp(op, operands(args)?, crate::core::Pos::NONE));
                    }
                    // A negative literal is a value; anything else negated
                    // is `-`.
                    ("-", 1) if !matches!(&args[0], Sx::Atom(a) if a.starts_with(|c: char| c.is_ascii_digit())) => {
                        return Some(Tm::PrimApp(Prim::Neg, vec![model_body(&args[0], Some(&Sort::Int), p, depth, m)?], crate::core::Pos::NONE));
                    }
                    ("+" | "-" | "*", n) if n > 1 => {
                        let op = match h.as_str() {
                            "+" => Prim::Add,
                            "-" => Prim::Sub,
                            _ => Prim::Mul,
                        };
                        return all(Some(&Sort::Int))?.into_iter().reduce(|a, b| Tm::PrimApp(op.clone(), vec![a, b], crate::core::Pos::NONE));
                    }
                    _ => {}
                }
            }
        }
        Sx::Atom(_) => {}
    }
    // A value of the model: a function's is a table of its own.
    match r {
        Some(f @ Sort::Fun(..)) => Some(model_fun(x, f, depth + 1, m)),
        _ => model_value(x, r, m),
    }
}

/// An integer in a model, `-3` as `(- 3)`.
fn integer(x: &Sx) -> Option<Tm> {
    match x {
        Sx::Atom(a) => number(a),
        Sx::List(l) => match (&l[..], l.get(1)) {
            ([Sx::Atom(h), _], Some(n)) if h == "-" => match integer(n)? {
                Tm::Lit(Lit::Num(n)) => Some(Tm::Lit(Lit::Num(-n))),
                Tm::Lit(Lit::Big(n)) => Some(Tm::Lit(Lit::Big(Rc::new(-(*n).clone())))),
                _ => None,
            },
            _ => None,
        },
    }
}

/// An integer in a model, without a sign.
fn number(a: &str) -> Option<Tm> {
    match a.parse::<i128>() {
        Ok(n) => Some(Tm::Lit(Lit::Num(n))),
        Err(_) => a.parse::<num_bigint::BigInt>().ok().map(|n| Tm::Lit(Lit::Big(Rc::new(n)))),
    }
}

/// A value of the constructor whose SMT symbol is `con`, with fields
/// `args`, of sort `s` where known.
fn model_con(con: &str, args: &[Sx], s: Option<&Sort>, m: &Shown) -> Option<Tm> {
    use crate::core::Shown as S;
    if is_base(con) {
        return Some(Tm::Shown(S::Elided));
    }
    let key = con.trim_matches('|');
    if m.hide.contains(at_any_sorts(key)) {
        return Some(m.cons.get(key).map_or(Tm::Shown(S::Elided), |(c, _)| Tm::Con(*c)));
    }
    let (c, fields) = m.cons.get(key)?;
    let ci = &m.g.cons[c.0 as usize];
    if fields.len() != args.len() {
        return None;
    }
    let mut all: Vec<Tm> = vec![Tm::Error; m.g.arity_ty(ci.ty)];
    // A field the solver doesn't have (a type) is shown as `…`.
    let mut shown: Vec<Tm> = vec![Tm::Shown(S::Elided); ci.fields.len()];
    for ((k, f), x) in fields.iter().zip(args) {
        let f = match s {
            Some(Sort::Data(_, a)) => subst(f, a),
            _ => f.clone(),
        };
        shown[*k] = match model_value(x, Some(&f), m) {
            Some(v) => v,
            // A nested type's value further in than the query looks: Z3
            // chose nothing about it (§7.3).
            // Of a type its declaration doesn't say.
            None if smt::is_held(&f) => Tm::Shown(S::Elided),
            None if matches!((x, &f), (Sx::Atom(a), Sort::Data(t, _)) if a.contains("!val!") && grow::growth(m.e).nested(m.e, *t)) => Tm::Shown(S::Elided),
            None => return None,
        };
    }
    all.extend(shown);
    Some(Tm::ConApp(*c, all))
}

/// Substitute Z3's `(let ((x v) …) body)` in a model value.
fn unlet(x: &Sx, env: &[(String, Sx)]) -> Sx {
    match x {
        Sx::Atom(a) => env.iter().rev().find(|(n, _)| n == a).map(|(_, v)| v.clone()).unwrap_or_else(|| x.clone()),
        Sx::List(items) => {
            if let (Some(Sx::Atom(h)), Some(Sx::List(binds)), Some(body)) = (items.first(), items.get(1), items.get(2)) {
                if h == "let" {
                    let mut env2 = env.to_vec();
                    for b in binds {
                        if let Sx::List(kv) = b {
                            if let (Some(Sx::Atom(n)), Some(v)) = (kv.first(), kv.get(1)) {
                                let v = unlet(v, &env2);
                                env2.push((n.clone(), v));
                            }
                        }
                    }
                    return unlet(body, &env2);
                }
            }
            Sx::List(items.iter().map(|i| unlet(i, env)).collect())
        }
    }
}

/// Bytes in a model: `(seq.++ (seq.unit 104) …)` → `b"h…"`.
fn seq_bytes(x: &Sx) -> Option<Vec<u8>> {
    match x {
        Sx::List(l) => match l.first() {
            Some(Sx::Atom(h)) if h == "seq.unit" => match l.get(1) {
                Some(Sx::Atom(n)) => n.parse::<u8>().ok().map(|b| vec![b]),
                _ => None,
            },
            Some(Sx::Atom(h)) if h == "seq.++" => {
                let mut v = Vec::new();
                for p in &l[1..] {
                    v.extend(seq_bytes(p)?);
                }
                Some(v)
            }
            Some(Sx::Atom(h)) if h == "as" => matches!(l.get(1), Some(Sx::Atom(a)) if a == "seq.empty").then(Vec::new),
            _ => None,
        },
        Sx::Atom(a) if a == "seq.empty" => Some(Vec::new()),
        _ => None,
    }
}

/// The text whose characters' scalar values are `x`, in a model.
fn seq_text(x: &Sx) -> Option<String> {
    seq_items(x)?.iter().map(|c| matches!(c, Sx::Atom(n) if n.parse::<u32>().is_ok()).then(|| char::from_u32(print_sx(c).parse().ok()?)).flatten()).collect()
}

/// The elements of a sequence in a model.
fn seq_items(x: &Sx) -> Option<Vec<Sx>> {
    match x {
        Sx::List(l) => match l.first() {
            Some(Sx::Atom(h)) if h == "seq.unit" => l.get(1).map(|e| vec![e.clone()]),
            Some(Sx::Atom(h)) if h == "seq.++" => {
                let mut v = Vec::new();
                for p in &l[1..] {
                    v.extend(seq_items(p)?);
                }
                Some(v)
            }
            Some(Sx::Atom(h)) if h == "as" => matches!(l.get(1), Some(Sx::Atom(a)) if a == "seq.empty").then(Vec::new),
            _ => None,
        },
        Sx::Atom(a) if a == "seq.empty" => Some(Vec::new()),
        _ => None,
    }
}

/// The SMT names of the constructors another package than `user`'s keeps
/// private (§6 rule 9): a counterexample in `user` doesn't show them.
fn private_cons(e: &Elab, user: &str) -> HashSet<String> {
    (0..e.g.cons.len())
        .map(|i| crate::core::ConId(i as u32))
        .filter(|c| e.hidden_from(user, crate::core::Marked::Con(*c)))
        .map(|c| smt::con_sym(e, c).trim_matches('|').to_string())
        .collect()
}

/// Whether `x` is a value of a constructor in `hide` (another package's
/// private one, §6 rule 9): one shown as `…` for that reason, not because
/// the model's value is one no program builds.
fn is_hidden(x: &Sx, hide: &HashSet<String>) -> bool {
    let con = match x {
        Sx::Atom(a) => a,
        Sx::List(items) => match items.first() {
            Some(Sx::Atom(h)) if h == "as" => match items.get(1) {
                Some(Sx::Atom(c)) => c,
                _ => return false,
            },
            Some(Sx::Atom(h)) => h,
            Some(Sx::List(l)) if matches!(l.first(), Some(Sx::Atom(a)) if a == "as") => match l.get(1) {
                Some(Sx::Atom(c)) => c,
                _ => return false,
            },
            _ => return false,
        },
    };
    hide.contains(at_any_sorts(con.trim_matches('|')))
}

/// The counterexample `text` gives, a model of `query`, for the variables
/// `by` names. A value of a constructor in `hide` (another package's private one, §6 rule 9) is
/// `…`; a variable whose whole value is one isn't listed, but variables
/// with the same such value are shown equal, as cowns are. A function
/// is `<function>` inside another value, and a variable whose whole value
/// is one isn't listed: it would say nothing.
fn render_model(e: &Elab, text: &str, query: &str, by: &smt::Shown, hide: &HashSet<String>) -> Text {
    let (shown, strings, arrays) = (&by.vars, &by.strings, &by.arrays);
    let from = e.g.defs.iter().position(|d| &*d.module == "std.collection.array" && &*d.name == "from").map(|i| crate::core::DefId(i as u32));
    let not = e.g.defs.iter().position(|d| &*d.module == "std.core" && &*d.name == "not").map(|i| crate::core::DefId(i as u32));
    let decls = query.lines().filter(|l| l.starts_with("(declare-sort ") || l.starts_with("(define-sort ") || l.starts_with("(declare-datatypes ")).map(|l| format!("{l}\n")).collect();
    let bag_def = |n: &str| e.g.defs.iter().position(|d| &*d.module == "std.collection.bag" && &*d.name == n).map(|i| crate::core::DefId(i as u32));
    let bag_of = bag_def("empty").zip(bag_def("add"));
    let m = Shown { e, g: &e.g, hide, cons: &by.cons, opened: &by.opened, from, not, decls, bag_of, ev: Default::default() };
    let sx = parse_sx(text);
    let Some(Sx::List(pairs)) = sx.first() else { return Text::new() };
    let mut found: Vec<(usize, Text)> = Vec::new();
    let mut cowns: Vec<(String, usize, Vec<Text>)> = Vec::new();
    for p in pairs {
        if let Sx::List(kv) = p {
            if let (Some(Sx::Atom(k)), Some(v)) = (kv.first(), kv.get(1)) {
                if let Some(pos) = shown.iter().position(|(n, _, _)| n == k) {
                    let v = unlet(v, &[]);
                    let sort = &shown[pos].2;
                    let t = match seq_bytes(&v) {
                        // An array of anything but `U8` (#624).
                        _ if arrays.contains(k) => {
                            let elem = match sort {
                                Sort::Seq(e) => Some(&**e),
                                _ => None,
                            };
                            seq_items(&v).and_then(|items| m.array(items.iter().map(|x| model_value(x, elem, &m)).collect::<Option<_>>()?))
                        }
                        _ if strings.contains(k) => Some(Shown::text(&v)),
                        Some(b) => Some(Tm::Lit(Lit::Bytes(Rc::from(b)))),
                        None => model_value(&v, Some(sort), &m),
                    };
                    let lvl: usize = k.trim_matches('|').rsplit('#').next().and_then(|n| n.parse().ok()).unwrap_or(pos);
                    // Values of abstract types (capabilities, type variables)
                    // say nothing useful, but which cowns are the same one
                    // does (§8.5): `x = y`.
                    let raw = print_sx(&v);
                    if raw.contains("std.cown.Cown") && raw.contains("!val!") || is_hidden(&v, hide) {
                        match cowns.iter_mut().find(|(r, _, _)| *r == raw) {
                            Some((_, _, names)) => names.push(shown[pos].1.clone()),
                            None => cowns.push((raw, lvl, vec![shown[pos].1.clone()])),
                        }
                    } else if let Some(t) = t {
                        found.push((lvl, text!("{} = {}", shown[pos].1, crate::core::show_marked(&e.g, &[] as &[crate::core::Name], &t))));
                    }
                }
            }
        }
    }
    found.extend(cowns.into_iter().filter(|c| c.2.len() > 1).map(|(_, lvl, names)| (lvl, names.joined(" = "))));
    found.sort();
    found.into_iter().map(|x| x.1).collect::<Vec<_>>().joined(", ")
}

#[cfg(test)]
mod tests {
    /// Empty retry batches and repeated queries keep their result slots
    /// when the worker count is smaller than the batch.
    #[test]
    fn sparse_query_batches_keep_their_results() {
        assert!(super::ask_produced(0, |_| unreachable!(), |_, _| unreachable!()).is_empty());
        assert_eq!(super::ask_all_out::<String>(&[None, None]), [None, None]);
        let query = super::options(super::FIRST_RLIMIT) + "(assert false)\n(check-sat)\n";
        let results = super::ask_all_out(&[None, Some(query.clone()), None, Some(query)]);
        assert_eq!(results, [None, Some("unsat\n".into()), None, Some("unsat\n".into())]);
    }

    /// Z3's answers in this process are found by the whole query: texts
    /// differing anywhere, by a line or a final newline alone, are told
    /// apart, and a text given again finds its answer.
    #[test]
    fn answers_are_found_by_the_whole_query() {
        let mut m = super::Memo::default();
        let queries = ["", "\n", "\n\n", "a", "a\n", "a\n\n", "\na", "a\nb", "a\nb\n", "b\na", "ab", "a\n\nb"];
        for (i, q) in queries.iter().enumerate() {
            assert_eq!(m.answer(q), None, "{q:?} isn't kept yet");
            m.keep(q, &i.to_string());
        }
        for (i, q) in queries.iter().enumerate() {
            assert_eq!(m.answer(q), Some(i.to_string()), "{q:?}");
        }
        assert_eq!(m.answer("c"), None);
        assert_eq!(m.answer("a\nc"), None);
    }

    /// A value the model gives that no program builds (`Bytes` holding
    /// elements past a byte) is shown as `…`, and its variable is listed:
    /// only a value of another package's private constructor is left out.
    #[test]
    fn an_unshowable_value_is_listed() {
        crate::with_big_stack(|| {
            use std::collections::HashSet;
            let model = "((|#xs#0| (seq.unit 300)) (|#ys#1| (seq.++ (seq.unit 300) (seq.unit 1))) (|#t#2| (|std.time.Instant| 5)))";
            let bytes = || super::Sort::Seq(Box::new(super::Sort::Int));
            let sorts = [bytes(), bytes(), super::Sort::Int];
            let shown = [("|#xs#0|", "xs"), ("|#ys#1|", "ys"), ("|#t#2|", "t")].map(|(k, n)| (k.to_string(), super::local_named(n)));
            let shown: Vec<_> = shown.into_iter().zip(sorts).map(|((k, n), s)| (k, n, s)).collect();
            let hide: HashSet<String> = ["std.time.Instant".to_string()].into();
            let by = super::smt::Shown { vars: shown, strings: Vec::new(), arrays: Vec::new(), cons: Default::default(), opened: Default::default(), opens: false };
            let (_, e) = crate::elaborate("main.ck", "module main\n", &std::env::temp_dir());
            let (e, _) = e.unwrap();
            assert_eq!(super::render_model(&e, model, "", &by, &hide).plain(), "xs = …, ys = …");
        })
    }

    /// A module verified before (#628) is proved for the compile-time gate
    /// (§8.9) by what it gave then: no query is built for it again.
    #[test]
    fn a_module_verified_before_builds_no_queries() {
        crate::with_big_stack(|| {
            let dir = std::env::temp_dir().join(format!("checkers-gate-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("lib.ck"), "module lib\n\nexport fn less a b -> r : a~Nat, b~Nat, b <= a, r~Nat\n    a - b\n").unwrap();
            let main = "module main\n\nimport lib\n\nlet SIZE = lib.less 9 4\n\nfn sized x -> r : x~Int, r~Int\n    x + SIZE\n";
            let first = crate::check_in("main.ck", main, &dir);
            assert_eq!(first.errors(), 0, "{}", first.report());
            let (_, e) = crate::elaborate("main.ck", main, &dir);
            let (e, _) = e.unwrap();
            let v = super::proved(&e, "lib");
            assert!(v.proved > 0, "lib's obligation counted");
            assert_eq!(v.asked, 0, "no query asked for a module verified before");
            let _ = std::fs::remove_dir_all(&dir);
        })
    }

    /// Programs whose conditions have type errors: no query made from them
    /// is one Z3 rejects (§7.3), however the error is reported.
    #[test]
    fn type_errors_make_no_query_z3_rejects() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        for name in ["tests/types/condition_type_error.ck", "tests/types/class_type_base_help.ck", "tests/types/class_type_pred_errors.ck"] {
            let path = root.join(name);
            let text = std::fs::read_to_string(&path).unwrap();
            let path = path.to_string_lossy().into_owned();
            let before = super::rejected();
            let c = crate::with_big_stack(move || crate::check(&path, &text));
            assert!(c.errors() > 0, "{name} has type errors");
            assert_eq!(super::rejected() - before, 0, "Z3 rejected a query checking {name}");
        }
    }

    /// A module whose proofs ask texts without lemmas for a model
    /// (`Query::without_lemmas`), at two instances of one parametric
    /// datatype: Z3 rejects none of them, each instance's sort declared once.
    #[test]
    fn texts_without_lemmas_make_no_query_z3_rejects() {
        let before = super::rejected();
        let c = crate::with_big_stack(|| crate::check("main.ck", "module main\n\nimport std.collection.set\n"));
        assert_eq!(c.errors(), 0, "{}", c.report());
        assert_eq!(super::rejected() - before, 0, "Z3 rejected a query checking std.collection.set");
    }

    /// A query with a pattern Z3 drops (an `ite` in it), solved on several
    /// threads at once: each answer is Z3's, whatever it warns of, and
    /// nothing crashes.
    #[test]
    fn a_dropped_pattern_neither_hides_the_answer_nor_crashes() {
        const GOAL: &str = "(declare-fun h (Int) Int)\n(assert (forall ((y Int)) (! (> (h y) 0) :pattern ((h (ite (> y 0) y 0))))))\n(assert (not (> (h 1) 0)))\n(check-sat)\n";
        let threads: Vec<_> = (0..8)
            .map(|_| std::thread::spawn(|| (0..50).map(|_| super::answer(super::run_z3(&(super::options(super::FIRST_RLIMIT) + GOAL)))).collect::<Vec<_>>()))
            .collect();
        for t in threads {
            assert!(t.join().unwrap().iter().all(|a| matches!(a, super::Answer::Unsat)));
        }
        assert!(matches!(super::answer("WARNING: (2,61): 'if' cannot be used in patterns.\nunsat\n".into()), super::Answer::Unsat));
    }

    /// Queries solved at the same time with different work limits (two
    /// programs checked on two threads) each run with their own: the small
    /// limit always gives up, the large one always proves.
    #[test]
    fn each_query_runs_with_its_own_work_limit() {
        const GOAL: &str = "(set-logic ALL)\n(declare-const x (_ BitVec 5))\n(declare-const y (_ BitVec 5))\n(declare-const z (_ BitVec 5))\n(assert (not (= (bvmul x (bvadd y z)) (bvadd (bvmul x y) (bvmul x z)))))\n(check-sat)\n";
        let said = |limit: u64| {
            std::thread::spawn(move || {
                let query = super::options(limit) + GOAL;
                let mut said: Vec<String> = (0..500).map(|_| super::run_z3(&query)).collect();
                said.dedup();
                said
            })
        };
        let threads = [said(50), said(50_000_000), said(50), said(50_000_000)];
        let said: Vec<Vec<String>> = threads.into_iter().map(|t| t.join().unwrap()).collect();
        let (gave_up, proved) = (vec!["unknown\n".to_string()], vec!["unsat\n".to_string()]);
        assert_eq!(said, [gave_up.clone(), proved.clone(), gave_up, proved]);
    }
}
