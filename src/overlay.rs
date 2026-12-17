//! Unsaved files (§15.5, #601): `ckc check --overlay FILE` gives text that
//! stands in for files on disk. Every source file the compiler reads goes
//! through `read`, so module resolution is the same with or without it.
//!
//! What a build looked at on disk goes through here too, so it can be
//! recorded (`record`): each file's text or absence, each file looked for,
//! each directory listed. A build whose recorded inputs are all unchanged
//! is not done again (`build_cache`).

use std::collections::HashMap;
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;

static OVERLAY: OnceLock<HashMap<PathBuf, String>> = OnceLock::new();

/// Install the overlay (once, before checking). Keys are paths as given.
pub fn set(files: impl IntoIterator<Item = (String, String)>) {
    let map = files.into_iter().map(|(p, t)| (absolute(Path::new(&p)), t)).collect();
    let _ = OVERLAY.set(map);
}

/// `path` made absolute and with `.` and `..` removed, without touching the
/// disk (an unsaved file need not exist).
pub fn absolute(path: &Path) -> PathBuf {
    let base = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    let mut out = PathBuf::new();
    for c in base.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            c => out.push(c),
        }
    }
    out
}

/// The text of a source file: from the overlay if it has it, else the disk.
pub fn read(path: &Path) -> std::io::Result<String> {
    let r = read_now(path);
    note(path, || Seen::Text(r.as_ref().ok().cloned()));
    r
}

fn read_now(path: &Path) -> std::io::Result<String> {
    if let Some(t) = OVERLAY.get().and_then(|m| m.get(&absolute(path))) {
        return Ok(t.clone());
    }
    std::fs::read_to_string(path)
}

/// Whether `path` is a file (an unsaved one too).
pub fn is_file(path: &Path) -> bool {
    let r = is_file_now(path);
    note(path, || Seen::File(r));
    r
}

fn is_file_now(path: &Path) -> bool {
    OVERLAY.get().is_some_and(|m| m.contains_key(&absolute(path))) || path.is_file()
}

/// The entries of directory `path`, sorted, each with whether it is a
/// directory; empty if it can't be read.
pub fn list_dir(path: &Path) -> Vec<(String, bool)> {
    let r = list_dir_now(path);
    note(path, || Seen::Dir(r.clone()));
    r
}

fn list_dir_now(path: &Path) -> Vec<(String, bool)> {
    let Ok(rd) = std::fs::read_dir(path) else { return Vec::new() };
    let mut out: Vec<(String, bool)> = rd.flatten().map(|e| (e.file_name().to_string_lossy().into_owned(), e.path().is_dir())).collect();
    out.sort();
    out
}

/// The entries of directory `path` that a search for a package's modules
/// depends on (§9.7): its directories and `.ck` files, none hidden nor
/// `target`; sorted, each with whether it is a directory. What else the
/// directory holds (`.checkers/`, a program built there) doesn't change it.
pub fn list_sources(path: &Path) -> Vec<(String, bool)> {
    let r = list_sources_now(path);
    note(path, || Seen::Sources(r.clone()));
    r
}

fn list_sources_now(path: &Path) -> Vec<(String, bool)> {
    let mut v = list_dir_now(path);
    v.retain(|(n, d)| !n.starts_with('.') && n != "target" && (*d || n.ends_with(".ck")));
    v
}

/// What a build saw of one path.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Seen {
    /// A file's text, or that it couldn't be read.
    Text(Option<String>),
    /// Whether it was a file.
    File(bool),
    /// A directory's entries.
    Dir(Vec<(String, bool)>),
    /// A directory's entries that are sources (`list_sources`).
    Sources(Vec<(String, bool)>),
}

impl Seen {
    /// Whether `path` still looks as it did.
    pub fn unchanged(&self, path: &Path) -> bool {
        match self {
            Seen::Text(t) => read_now(path).ok() == *t,
            Seen::File(f) => is_file_now(path) == *f,
            Seen::Dir(d) => list_dir_now(path) == *d,
            Seen::Sources(d) => list_sources_now(path) == *d,
        }
    }
}

/// Each path looked at since `record` began, and how, in order; the first
/// look at a path and kind is what counts (a module's text is read once).
static RECORD: std::sync::Mutex<Option<Vec<(PathBuf, Seen)>>> = std::sync::Mutex::new(None);

/// Record from now on what is read (`recorded`).
pub fn record() {
    *RECORD.lock().unwrap_or_else(|e| e.into_inner()) = Some(Vec::new());
}

/// What was looked at since `record`, each path and kind once.
pub fn recorded() -> Vec<(PathBuf, Seen)> {
    RECORD.lock().unwrap_or_else(|e| e.into_inner()).take().unwrap_or_default()
}

fn note(path: &Path, seen: impl FnOnce() -> Seen) {
    let mut r = RECORD.lock().unwrap_or_else(|e| e.into_inner());
    let Some(r) = r.as_mut() else { return };
    let seen = seen();
    let path = absolute(path);
    let kind = |s: &Seen| std::mem::discriminant(s);
    if !r.iter().any(|(p, s)| *p == path && kind(s) == kind(&seen)) {
        r.push((path, seen));
    }
}
