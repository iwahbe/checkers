//! Builds done before, not done again (§15.1): `ckc build` keeps each
//! program it compiles in `.checkers/programs/` beside the file,
//! with what it was built from in `.checkers/builds/`: the text of every
//! file the build read (the standard library's and packages' too), every
//! file it looked for and didn't find, every directory it listed, and a key
//! holding everything else the program depends on (`ckc` itself, the
//! runtime library, the options and the environment variables that change
//! what is built). When all of that is as it was, the program kept is the
//! build's result, and nothing is checked, proved or compiled.
//!
//! Inputs are compared by their whole text, never by a digest: a digest
//! only finds where a build is kept.

use crate::overlay::{self, Seen};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

/// Environment variables that change neither the program built nor what
/// its build reports: the program's own (read when it runs) and those
/// printing how `ckc` spent its time.
const IGNORED: &[&str] = &[
    "CHECKERS_THREADS",
    "CHECKERS_RC_CHECK",
    "CHECKERS_ALLOCATED",
    "CHECKERS_PHASE_TIME",
    "CHECKERS_CACHE_STATS",
    "CHECKERS_PEAK_HEAP",
    "CHECKERS_STD_CACHE",
    "CHECKERS_ELAB_ROUNDTRIP",
    "CHECKERS_COMPILED",
];

/// Environment variables that ask to see the compiler's work: with one of
/// them, every build is done afresh and none is kept.
const SHOW_WORK: &[&str] = &[
    "CHECKERS_NATIVE_DUMP",
    "CHECKERS_RC_ATOMICS",
    "CHECKERS_SMT_DUMP",
    "CHECKERS_SMT_TIME",
    "CHECKERS_KNOWN_TRACE",
    "CHECKERS_KNOWN_DUMP",
    "CHECKERS_ELAB_TIME",
    "CHECKERS_RC_STEPS",
    "CHECKERS_SPEC_STEPS",
    "CHECKERS_CODE_SIZE",
    "CHECKERS_UNKNOWNS",
];

/// Where one build of one program is kept.
pub struct Cache {
    /// The `.checkers` directory.
    dir: PathBuf,
    key: String,
    /// The build's record: `builds/` and the key's digest.
    record: PathBuf,
    /// The pack of its functions' machine code (`code_cache`): one for
    /// each program and mode, whatever the rest of the key.
    code: PathBuf,
}

/// A build found unchanged.
pub struct Hit {
    /// The program, an executable.
    pub program: PathBuf,
    /// What the build reported (warnings).
    pub report: String,
}

impl Cache {
    /// The cache of building `name` (as given) with `release`, in the
    /// `.checkers` directory `dir`; None when a build can't be kept: no
    /// runtime library to link with, or the environment asks to see the
    /// compiler's work.
    pub fn new(dir: PathBuf, name: &str, release: bool, tests: bool) -> Option<Cache> {
        let mut env: Vec<(String, String)> = std::env::vars_os()
            .filter_map(|(k, v)| Some((k.into_string().ok()?, v.to_string_lossy().into_owned())))
            .filter(|(k, _)| (k.starts_with("CHECKERS_") && !IGNORED.contains(&k.as_str())) || k == "CC")
            .collect();
        if env.iter().any(|(k, _)| SHOW_WORK.contains(&k.as_str())) {
            return None;
        }
        env.sort();
        let rt = crate::native::runtime_library().ok()?;
        let pkgs = crate::elab::stdlib::packages();
        let mut dirs: Vec<String> = pkgs.dirs.iter().map(|(k, d)| format!("{k}={}", overlay::absolute(d).display())).collect();
        dirs.sort();
        let mut uses: Vec<String> = pkgs.uses.iter().map(|(k, l)| format!("{k}={}", l.join(","))).collect();
        uses.sort();
        let mut key = String::from("checkers build 1\n");
        key += &format!("{}\n", crate::verify::tool_identity());
        key += &format!("runtime {} {}\n", rt.display(), stamp(&rt).unwrap_or_default());
        key += &format!("file {name:?} {:?}\n", overlay::absolute(Path::new(name)));
        key += &format!("release {release}\n");
        key += &format!("tests {tests}\n");
        key += &format!("packages {dirs:?}\nuses {uses:?}\n");
        for (k, v) in env {
            key += &format!("env {k}={v:?}\n");
        }
        let record = dir.join("builds").join(crate::verify::digest(&key));
        let code = dir.join("code").join(crate::verify::digest(&format!("{:?} {release}{}", overlay::absolute(Path::new(name)), if tests { " tests" } else { "" })));
        Some(Cache { dir, key, record, code })
    }

    /// The program kept for this build, if everything it was built from is
    /// as it was.
    pub fn lookup(&self) -> Option<Hit> {
        let bytes = std::fs::read(&self.record).ok()?;
        let r = Record::parse(&bytes)?;
        if r.key != self.key.as_bytes() {
            return None;
        }
        for (path, seen) in &r.inputs {
            if !seen.unchanged(path) {
                return None;
            }
        }
        let program = self.dir.join("programs").join(std::ffi::OsStr::from_bytes(r.program));
        program.is_file().then(|| Hit { program, report: String::from_utf8_lossy(r.report).into_owned() })
    }

    /// Where this build's functions' machine code is kept, and what else
    /// it depends on: the whole key.
    pub fn code(&self) -> crate::code_cache::Place {
        crate::code_cache::Place { path: self.code.clone(), header: self.key.clone() }
    }

    /// Where to write a new program for this build.
    pub fn new_program(&self) -> PathBuf {
        let _ = std::fs::create_dir_all(self.dir.join("programs"));
        self.dir.join("programs").join(crate::known_cache::unique())
    }

    /// Keep `program` (from `new_program`) as this build's, built from
    /// `inputs` (`overlay::recorded`), with `report`. The program this
    /// build kept before is removed.
    pub fn store(&self, program: &Path, report: &str, inputs: &[(PathBuf, Seen)]) {
        let Some(name) = program.file_name() else { return };
        let mut out = Vec::new();
        field(&mut out, MAGIC);
        field(&mut out, self.key.as_bytes());
        field(&mut out, name.as_bytes());
        field(&mut out, report.as_bytes());
        for (path, seen) in inputs {
            field(&mut out, path.as_os_str().as_bytes());
            match seen {
                Seen::Text(Some(t)) => {
                    field(&mut out, b"text");
                    field(&mut out, t.as_bytes());
                }
                Seen::Text(None) => field(&mut out, b"unread"),
                Seen::File(true) => field(&mut out, b"file"),
                Seen::File(false) => field(&mut out, b"nofile"),
                Seen::Dir(es) | Seen::Sources(es) => {
                    field(&mut out, if matches!(seen, Seen::Dir(_)) { b"dir" } else { b"sources" });
                    field(&mut out, es.len().to_string().as_bytes());
                    for (n, d) in es {
                        field(&mut out, n.as_bytes());
                        field(&mut out, if *d { b"d" } else { b"f" });
                    }
                }
            }
        }
        let old = std::fs::read(&self.record).ok();
        let Some(dir) = self.record.parent() else { return };
        if std::fs::create_dir_all(dir).is_err() {
            return;
        }
        // Written whole, then renamed: a reader never sees half of it.
        let tmp = dir.join(format!(".{}", crate::known_cache::unique()));
        if std::fs::write(&tmp, out).is_err() || std::fs::rename(&tmp, &self.record).is_err() {
            let _ = std::fs::remove_file(&tmp);
            return;
        }
        if let Some(old) = old.as_deref().and_then(Record::parse) {
            if old.program != name.as_bytes() {
                let _ = std::fs::remove_file(self.dir.join("programs").join(std::ffi::OsStr::from_bytes(old.program)));
            }
        }
    }

    /// Make `out` a copy of `program`, unless it is one already: the copy
    /// this cache made last, unchanged since.
    pub fn place(&self, program: &Path, out: &Path) -> Result<(), String> {
        let abs = overlay::absolute(out);
        let note = self.dir.join("builds").join(format!("out-{}", crate::verify::digest(&abs.to_string_lossy())));
        let want = |stamp: &str| {
            let mut t = Vec::new();
            field(&mut t, abs.as_os_str().as_bytes());
            field(&mut t, program.as_os_str().as_bytes());
            field(&mut t, stamp.as_bytes());
            t
        };
        if let Some(s) = stamp(out) {
            if std::fs::read(&note).is_ok_and(|n| n == want(&s)) {
                return Ok(());
            }
        }
        // Copied beside it, then renamed: `out` may be running.
        let tmp = abs.with_file_name(format!(".{}.{}", abs.file_name().map(|n| n.to_string_lossy()).unwrap_or_default(), crate::known_cache::unique()));
        if let Err(e) = std::fs::copy(program, &tmp).and_then(|_| std::fs::rename(&tmp, out)) {
            let _ = std::fs::remove_file(&tmp);
            return Err(format!("cannot write `{}`: {e}", out.display()));
        }
        if let Some(s) = stamp(out) {
            let _ = std::fs::create_dir_all(self.dir.join("builds"));
            let tmp = self.dir.join("builds").join(format!(".{}", crate::known_cache::unique()));
            if std::fs::write(&tmp, want(&s)).is_err() || std::fs::rename(&tmp, &note).is_err() {
                let _ = std::fs::remove_file(&tmp);
            }
        }
        Ok(())
    }
}

/// A file's size, time, device and inode, as text: what tells a file
/// another process wrote, without reading it.
fn stamp(path: &Path) -> Option<String> {
    use std::os::unix::fs::MetadataExt;
    let m = std::fs::metadata(path).ok()?;
    Some(format!("{} {}.{} {} {}", m.len(), m.mtime(), m.mtime_nsec(), m.dev(), m.ino()))
}

const MAGIC: &[u8] = b"checkers build record 1";

/// Appends one field: its length, then its bytes.
fn field(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(b.len().to_string().as_bytes());
    out.push(b':');
    out.extend_from_slice(b);
}

/// A build's record, read back.
struct Record<'a> {
    key: &'a [u8],
    program: &'a [u8],
    report: &'a [u8],
    inputs: Vec<(PathBuf, Seen)>,
}

impl<'a> Record<'a> {
    fn parse(b: &'a [u8]) -> Option<Record<'a>> {
        let mut at = 0;
        let mut next = || -> Option<&'a [u8]> {
            let colon = at + b.get(at..)?.iter().position(|c| *c == b':')?;
            let len: usize = std::str::from_utf8(&b[at..colon]).ok()?.parse().ok()?;
            let f = b.get(colon + 1..colon + 1 + len)?;
            at = colon + 1 + len;
            Some(f)
        };
        if next()? != MAGIC {
            return None;
        }
        let (key, program, report) = (next()?, next()?, next()?);
        let mut inputs = Vec::new();
        while let Some(path) = next() {
            let path = PathBuf::from(std::ffi::OsStr::from_bytes(path));
            let text = |f: &[u8]| String::from_utf8(f.to_vec()).ok();
            let seen = match next()? {
                b"text" => Seen::Text(Some(text(next()?)?)),
                b"unread" => Seen::Text(None),
                b"file" => Seen::File(true),
                b"nofile" => Seen::File(false),
                kind @ (b"dir" | b"sources") => {
                    let n: usize = std::str::from_utf8(next()?).ok()?.parse().ok()?;
                    let mut es = Vec::new();
                    for _ in 0..n {
                        es.push((text(next()?)?, next()? == b"d"));
                    }
                    if kind == b"dir" { Seen::Dir(es) } else { Seen::Sources(es) }
                }
                _ => return None,
            };
            inputs.push((path, seen));
        }
        Some(Record { key, program, report, inputs })
    }
}
