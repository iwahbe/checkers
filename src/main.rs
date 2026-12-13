//! `ckc`, the compiler's command-line driver (#587).

use std::alloc::{GlobalAlloc, Layout};
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, AtomicIsize, Ordering::Relaxed};

#[global_allocator]
static GLOBAL: Heap = Heap;

/// mimalloc, counting the bytes in use and their peak when
/// `CHECKERS_PEAK_HEAP=1` asks for it (printed at exit). Unlike the
/// process's peak resident memory, the peak is exact and the same in every
/// run: it holds neither the allocator's free pages nor Z3's memory nor the
/// program's code, so a test can tell how memory grows with a program from
/// small programs (`tests/scaling.rs`).
struct Heap;

static COUNTING: AtomicBool = AtomicBool::new(false);
// Signed: a block allocated before counting starts may be freed after.
static IN_USE: AtomicIsize = AtomicIsize::new(0);
static PEAK: AtomicIsize = AtomicIsize::new(0);

impl Heap {
    fn grew(n: usize) {
        if COUNTING.load(Relaxed) {
            let n = n as isize;
            let now = IN_USE.fetch_add(n, Relaxed) + n;
            PEAK.fetch_max(now, Relaxed);
        }
    }
    fn shrank(n: usize) {
        if COUNTING.load(Relaxed) {
            IN_USE.fetch_sub(n as isize, Relaxed);
        }
    }
}

// SAFETY: each call is mimalloc's; the counts don't touch the memory.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        Heap::grew(layout.size());
        unsafe { mimalloc::MiMalloc.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        Heap::grew(layout.size());
        unsafe { mimalloc::MiMalloc.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        Heap::shrank(layout.size());
        unsafe { mimalloc::MiMalloc.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // Both blocks are held while the contents move.
        Heap::grew(new_size);
        Heap::shrank(layout.size());
        unsafe { mimalloc::MiMalloc.realloc(ptr, layout, new_size) }
    }
}

const USAGE: &str = "\
ckc — the Checkers compiler (usually run through `checkers`, the build tool)

USAGE:
    ckc run [--threads N] [--overlay MAP] <FILE.ck> [ARG]...
                                               check and prove, then run `main` with ARGs
                                               (N worker threads, default: cores; 1 is deterministic)
    ckc build [--release] <FILE.ck> -o <PROGRAM>
                                               check and prove, then write an executable
                                               (its threads: CHECKERS_THREADS, default: cores);
                                               --release refuses any `admit` the program relies on
    ckc check [--deny-warnings] <FILE.ck>...   type-check and run `check`s; report diagnostics
    ckc check --json [--overlay MAP] <FILE.ck> the same as JSON lines, phase by phase, for tools (§15.5);
                                               MAP is a JSON object from paths to unsaved text
                                               (`-`: read it from standard input)

    check, run, build and stage reuse Z3's answers, and the elaborated imports,
    from `.checkers/` beside the file; --no-cache (before the file) or
    CHECKERS_NO_CACHE=1 turns that off, and CHECKERS_CACHE_STATS=1 prints how
    many were reused, on standard error.

    Before the file, packages (`checkers` passes these from checkers.json):
      --package NAME=DIR    a dependency, importable as `NAME.module`
      --uses PKG=A,B        the packages PKG may import (`.` is this program's own)
    ckc complete [--overlay MAP] <FILE.ck> LINE COL
                                               what can be written at LINE, COL (from 0, the
                                               column in bytes), as JSON lines (§15.5)
    ckc index [--overlay MAP] <FILE.ck>        the names of every module of FILE's package
                                               (the files under the directory its module
                                               name is relative to), as JSON lines
    ckc stage <FILE.ck>                        print each function's code as compiled, with
                                               what is known when compiling computed (§8.9)
    ckc parse <FILE.ck>                        print the syntax tree
    ckc --version
";

fn main() -> ExitCode {
    let peak_heap = std::env::var_os("CHECKERS_PEAK_HEAP").is_some();
    // Counted from here: what was allocated before isn't freed after.
    COUNTING.store(peak_heap, Relaxed);
    // The elaborator recurses deeply, so everything runs on a big stack.
    let code = checkers::with_big_stack(|| {
        let args: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
        cli(&args)
    });
    if peak_heap {
        eprintln!("peak heap: {} bytes", PEAK.load(Relaxed));
    }
    ExitCode::from(code)
}

static NO_CACHE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Cache Z3's answers beside `path`'s module root (#591), unless
/// `--no-cache` or `CHECKERS_NO_CACHE` says not to.
fn use_cache(path: &str) {
    let off = NO_CACHE.load(std::sync::atomic::Ordering::Relaxed) || std::env::var_os("CHECKERS_NO_CACHE").is_some();
    checkers::verify::set_cache((!off).then(|| checkers::dir_of(path).join(".checkers")));
    // The standard library's proofs, kept apart, with `--no-cache` too: for
    // the golden tests only, which share one directory between all their
    // processes. Not described to users.
    checkers::verify::set_std_cache(std::env::var_os("CHECKERS_STD_CACHE").filter(|d| !d.is_empty()).map(Into::into));
}

/// `ckc`'s own argument `a` that isn't UTF-8 (§15.1).
fn not_utf8(a: &std::ffi::OsStr) -> u8 {
    let mut shown = String::new();
    for c in a.as_encoded_bytes().utf8_chunks() {
        shown.push_str(c.valid());
        for b in c.invalid() {
            shown.push_str(&format!("\\x{b:02x}"));
        }
    }
    eprintln!("error: argument `{shown}` isn't UTF-8");
    2
}

fn cli(os_args: &[std::ffi::OsString]) -> u8 {
    // `ckc`'s own arguments are UTF-8 (checked below); a program's are
    // given to it as bytes (§13.4), so their text here is only counted.
    let args: Vec<String> = os_args.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    // Options before the file (after it, arguments are the program's):
    // `--no-cache`, and the packages of this build (#608).
    let first_file = args.iter().position(|a| a.ends_with(".ck")).unwrap_or(args.len());
    // Up to the file, every argument is `ckc`'s own.
    if let Some(a) = os_args[..(first_file + 1).min(args.len())].iter().find(|a| a.to_str().is_none()) {
        return not_utf8(a);
    }
    let mut kept: Vec<String> = Vec::new();
    // Each kept argument's bytes: a program run gets them as they are (§13.4).
    let mut kept_bytes: Vec<Vec<u8>> = Vec::new();
    let mut pkgs = checkers::elab::stdlib::Packages::default();
    let mut uses: Vec<(String, Vec<String>)> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if i < first_file && (a == "--package" || a == "--uses") {
            let Some(v) = args.get(i + 1).filter(|_| i + 1 < first_file) else {
                eprintln!("error: `{a}` needs a value: `{a} NAME=…`\n\n{USAGE}");
                return 2;
            };
            let Some((k, rest)) = v.split_once('=') else {
                eprintln!("error: `{a} {v}`: expected `NAME=…`");
                return 2;
            };
            if a == "--package" {
                let dir = std::path::Path::new(rest);
                if !dir.is_dir() {
                    eprintln!("error: `--package {v}`: no directory `{rest}`");
                    return 2;
                }
                if k == "std" || k == "." || k.is_empty() {
                    eprintln!("error: `--package {v}`: `{k}` can't name a package");
                    return 2;
                }
                pkgs.dirs.insert(k.to_string(), dir.to_path_buf());
            } else {
                let list = rest.split(',').filter(|x| !x.is_empty()).map(str::to_string).collect();
                uses.push((k.to_string(), list));
            }
            i += 2;
            continue;
        }
        if i < first_file && a == "--no-cache" {
            NO_CACHE.store(true, std::sync::atomic::Ordering::Relaxed);
        } else {
            kept.push(args[i].clone());
            kept_bytes.push(os_args[i].as_encoded_bytes().to_vec());
        }
        i += 1;
    }
    for (k, list) in uses {
        for n in list.iter().chain(std::iter::once(&k).filter(|k| *k != ".")) {
            if !pkgs.dirs.contains_key(n) {
                eprintln!("error: `--uses {k}=…` names `{n}`, which no `--package` gives");
                return 2;
            }
        }
        pkgs.uses.insert(k, list);
    }
    // After the file, the arguments are the program's for `run` only.
    if kept.first().map(String::as_str) != Some("run") {
        if let Some(a) = os_args.iter().skip(first_file + 1).find(|a| a.to_str().is_none()) {
            return not_utf8(a);
        }
    }
    checkers::elab::stdlib::set_packages(pkgs);
    let args = kept;
    // What a build reads, from the standard library's place on, is kept
    // with the program it builds (`build_cache`).
    if matches!(args.first().map(String::as_str), Some("run" | "build")) {
        checkers::overlay::record();
    }
    let args = &args[..];
    let needs_std = !matches!(args.first().map(String::as_str), None | Some("--version" | "--help" | "-h"));
    if needs_std {
        if let Err(e) = checkers::elab::stdlib::dir() {
            eprintln!("{e}");
            return 2;
        }
    }
    let code = match args.first().map(String::as_str) {
        Some("run") => return run(&args[1..], &kept_bytes[1..]),
        Some("build") => return build(&args[1..]),
        Some("stage") => return stage(&args[1..]),
        Some("check") => check(&args[1..]),
        Some("complete") => complete(&args[1..]),
        Some("index") => index(&args[1..]),
        Some("parse") => parse(&args[1..]),
        Some("doc") => doc(&args[1..]),
        Some("--version") | Some("-V") => {
            println!("ckc {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        Some("--help") | Some("-h") | None => {
            print!("{USAGE}");
            ExitCode::SUCCESS
        }
        Some(other) => {
            eprintln!("error: unknown command `{other}`\n\n{USAGE}");
            ExitCode::from(2)
        }
    };
    if code == ExitCode::SUCCESS {
        0
    } else if code == ExitCode::FAILURE {
        1
    } else {
        2
    }
}

fn stage(args: &[String]) -> u8 {
    let [path] = args else {
        eprintln!("error: `stage` takes exactly one file\n\n{USAGE}");
        return 2;
    };
    let Ok(text) = read(path) else { return 2 };
    use_cache(path);
    match checkers::stage(path, &text, &checkers::dir_of(path)) {
        Ok((report, shown)) => {
            eprint!("{report}");
            print!("{shown}");
            0
        }
        Err(report) => {
            eprint!("{report}");
            1
        }
    }
}

/// `ckc run`: `args` after the command, and the bytes of each, which the
/// program gets after its file.
fn run(args: &[String], bytes: &[Vec<u8>]) -> u8 {
    let mut threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let mut args = args;
    loop {
        match args.first().map(String::as_str) {
            // Before the file only: what follows it is the program's.
            Some("--overlay") => {
                if take_overlay(&args[..args.len().min(2)]).is_err() {
                    return 2;
                }
                args = &args[args.len().min(2)..];
            }
            Some("--threads") => {
                match args.get(1).and_then(|n| n.parse::<usize>().ok()).filter(|n| *n >= 1) {
                    Some(n) => threads = n,
                    None => {
                        eprintln!("error: `--threads` needs a number of threads, at least 1\n\n{USAGE}");
                        return 2;
                    }
                }
                args = &args[2..];
            }
            Some(o) if o.starts_with("--") => {
                eprintln!("error: `run` has no option `{o}`\n\n{USAGE}");
                return 2;
            }
            _ => break,
        }
    }
    let Some(path) = args.first() else {
        eprintln!("error: `run` needs a file\n\n{USAGE}");
        return 2;
    };
    let text = match read(path) {
        Ok(t) => t,
        Err(_) => return 2,
    };
    use_cache(path);
    // Options are taken from the front, so the program's are the last.
    let program = &bytes[bytes.len() - (args.len() - 1)..];
    let start = std::time::Instant::now();
    let cache = build_cache(path, false);
    if let Some(hit) = cache.as_ref().and_then(|c| c.lookup()) {
        eprint!("{}", hit.report);
        reused(path, start);
        // Only if the program kept can't be started: built again below.
        let _ = exec(&hit.program, program, threads);
    }
    let mut ready = match checkers::prepare(path, &text, &checkers::dir_of(path), false) {
        Ok(r) => r,
        Err(ran) => {
            eprint!("{}", ran.report);
            return ran.code;
        }
    };
    // Kept as an executable, so running it again compiles nothing; in
    // memory without a runtime library or C compiler to link with.
    if let Some(c) = &cache {
        let exe = c.new_program();
        match ready.write(&exe, Some(c.code())) {
            Ok(report) => {
                eprint!("{report}");
                c.store(&exe, &report, &checkers::overlay::recorded());
                let _ = exec(&exe, program, threads);
                // It couldn't be started: run in memory, its warnings shown.
                let ran = ready.run(program, threads);
                eprint!("{}", ran.report);
                return ran.code;
            }
            Err(checkers::NotWritten::Program(ran)) => {
                let _ = std::fs::remove_file(&exe);
                eprint!("{}", ran.report);
                return ran.code;
            }
            Err(checkers::NotWritten::Tool(_)) => {
                let _ = std::fs::remove_file(&exe);
            }
        }
    }
    let ran = ready.run(program, threads);
    eprint!("{}", ran.report);
    ran.code
}

/// The cache of this build (`build_cache`), unless caching is off.
fn build_cache(path: &str, release: bool) -> Option<checkers::build_cache::Cache> {
    let off = NO_CACHE.load(std::sync::atomic::Ordering::Relaxed) || std::env::var_os("CHECKERS_NO_CACHE").is_some();
    if off {
        return None;
    }
    checkers::build_cache::Cache::new(checkers::dir_of(path).join(".checkers"), path, release)
}

/// `CHECKERS_PHASE_TIME`: a build found unchanged, and how long that took.
fn reused(path: &str, start: std::time::Instant) {
    if checkers::phase::on() {
        eprintln!("{path}: unchanged {:.1} ms", start.elapsed().as_secs_f64() * 1000.0);
    }
}

/// Run `exe` in place of `ckc` (the same process) with the program's
/// arguments and threads; returns only if it can't be started.
fn exec(exe: &std::path::Path, args: &[Vec<u8>], threads: usize) -> std::io::Error {
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::process::CommandExt;
    std::process::Command::new(exe)
        .args(args.iter().map(|a| std::ffi::OsStr::from_bytes(a)))
        .env("CHECKERS_THREADS", threads.to_string())
        .exec()
}

fn build(args: &[String]) -> u8 {
    let mut release = false;
    let mut out: Option<String> = None;
    let mut file: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--release" => release = true,
            "-o" => {
                i += 1;
                out = args.get(i).cloned();
            }
            o if o.starts_with("--") => {
                eprintln!("error: `build` has no option `{o}`\n\n{USAGE}");
                return 2;
            }
            f => file = Some(f.to_string()),
        }
        i += 1;
    }
    let (Some(path), Some(out)) = (file, out) else {
        eprintln!("error: `build` needs a file and `-o PROGRAM`\n\n{USAGE}");
        return 2;
    };
    let text = match read(&path) {
        Ok(t) => t,
        Err(_) => return 2,
    };
    use_cache(&path);
    let out = std::path::Path::new(&out);
    let start = std::time::Instant::now();
    let Some(cache) = build_cache(&path, release) else {
        let ran = checkers::build(&path, &text, &checkers::dir_of(&path), out, release);
        eprint!("{}", ran.report);
        return ran.code;
    };
    if let Some(hit) = cache.lookup() {
        match cache.place(&hit.program, out) {
            Ok(()) => {
                eprint!("{}", hit.report);
                reused(&path, start);
                return 0;
            }
            Err(e) if hit.program.is_file() => {
                eprint!("{}", hit.report);
                eprintln!("error: {e}");
                return 2;
            }
            // Removed by another build meanwhile: built again below.
            Err(_) => {}
        }
    }
    let mut ready = match checkers::prepare(&path, &text, &checkers::dir_of(&path), release) {
        Ok(r) => r,
        Err(ran) => {
            eprint!("{}", ran.report);
            return ran.code;
        }
    };
    let exe = cache.new_program();
    let report = match ready.write(&exe, Some(cache.code())) {
        Ok(report) => report,
        Err(e) => {
            let _ = std::fs::remove_file(&exe);
            match e {
                checkers::NotWritten::Program(ran) => eprint!("{}", ran.report),
                checkers::NotWritten::Tool(msg) => eprintln!("{}error: {msg}", ready.report()),
            }
            return 2;
        }
    };
    eprint!("{report}");
    // Copied before it is kept: once kept, another build may replace it.
    let placed = cache.place(&exe, out);
    cache.store(&exe, &report, &checkers::overlay::recorded());
    match placed {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("error: {e}");
            2
        }
    }
}

fn read(path: &str) -> Result<String, ExitCode> {
    checkers::overlay::read(std::path::Path::new(path)).map_err(|e| {
        eprintln!("error: cannot read `{path}`: {e}");
        ExitCode::from(2)
    })
}

/// `--overlay FILE`: unsaved text for some paths (§15.5). The other
/// arguments.
fn take_overlay(args: &[String]) -> Result<Vec<&String>, ExitCode> {
    let mut rest: Vec<&String> = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--overlay" {
            let Some(f) = it.next() else {
                eprintln!("error: `--overlay` needs a file\n\n{USAGE}");
                return Err(ExitCode::from(2));
            };
            // `-`: standard input (a language server pipes it, §15.5).
            let text = if f == "-" {
                let mut t = String::new();
                std::io::Read::read_to_string(&mut std::io::stdin(), &mut t).map(|_| t)
            } else {
                std::fs::read_to_string(f)
            };
            let parsed = text.map_err(|e| e.to_string()).and_then(|t| checkers::json::string_object(&t));
            match parsed {
                Ok(m) => checkers::overlay::set(m),
                Err(e) => {
                    eprintln!("error: `--overlay {f}`: {e}");
                    return Err(ExitCode::from(2));
                }
            }
        } else {
            rest.push(a);
        }
    }
    Ok(rest)
}

/// `ckc complete [--overlay MAP] FILE LINE COL` (#626).
fn complete(args: &[String]) -> ExitCode {
    let rest = match take_overlay(args) {
        Ok(r) => r,
        Err(c) => return c,
    };
    let nums = |s: &String| s.parse::<usize>().ok();
    let [path, line, col] = rest.as_slice() else {
        eprintln!("error: `complete` takes a file, a line and a column\n\n{USAGE}");
        return ExitCode::from(2);
    };
    let (Some(line), Some(col)) = (nums(line), nums(col)) else {
        eprintln!("error: `complete`: the line and column are numbers from 0\n\n{USAGE}");
        return ExitCode::from(2);
    };
    let text = match read(path) {
        Ok(t) => t,
        Err(c) => return c,
    };
    use std::io::Write;
    let stdout = std::io::stdout();
    let mut lock = stdout.lock();
    checkers::complete_json(path, &text, &checkers::dir_of(path), line, col, &mut |l| {
        let _ = writeln!(lock, "{l}");
    });
    ExitCode::SUCCESS
}

/// `ckc index [--overlay MAP] FILE` (#648).
fn index(args: &[String]) -> ExitCode {
    let rest = match take_overlay(args) {
        Ok(r) => r,
        Err(c) => return c,
    };
    let [path] = rest.as_slice() else {
        eprintln!("error: `index` takes exactly one file\n\n{USAGE}");
        return ExitCode::from(2);
    };
    let text = match read(path) {
        Ok(t) => t,
        Err(c) => return c,
    };
    use std::io::Write;
    let stdout = std::io::stdout();
    let mut lock = stdout.lock();
    checkers::index_json(path, &text, &mut |l| {
        let _ = writeln!(lock, "{l}");
    });
    ExitCode::SUCCESS
}

fn check(args: &[String]) -> ExitCode {
    let deny = args.iter().any(|a| a == "--deny-warnings");
    let json = args.iter().any(|a| a == "--json");
    let rest = match take_overlay(args) {
        Ok(r) => r,
        Err(c) => return c,
    };
    let files: Vec<&String> = rest.into_iter().filter(|a| !a.starts_with("--")).collect();
    if json {
        let [path] = files.as_slice() else {
            eprintln!("error: `check --json` takes exactly one file\n\n{USAGE}");
            return ExitCode::from(2);
        };
        let text = match read(path) {
            Ok(t) => t,
            Err(c) => return c,
        };
        use_cache(path);
        use std::io::Write;
        let stdout = std::io::stdout();
        let mut lock = stdout.lock();
        let failed = checkers::check_json(path, &text, &checkers::dir_of(path), &mut |line| {
            let _ = writeln!(lock, "{line}");
            let _ = lock.flush();
        });
        return if failed { ExitCode::FAILURE } else { ExitCode::SUCCESS };
    }
    if files.is_empty() {
        eprintln!("error: no input files\n\n{USAGE}");
        return ExitCode::from(2);
    }
    let mut failed = false;
    for path in files {
        let text = match read(path) {
            Ok(t) => t,
            Err(c) => return c,
        };
        use_cache(path);
        let c = checkers::check(path, &text);
        eprint!("{}", c.report());
        if c.errors() > 0 || (deny && c.warnings() > 0) {
            failed = true;
        }
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// `ckc doc FILE`: the module's documentation as JSON lines (§15.6).
fn doc(args: &[String]) -> ExitCode {
    if args == ["--std"] {
        return doc_std();
    }
    let [path] = args else {
        eprintln!("error: `doc` takes exactly one file\n\n{USAGE}");
        return ExitCode::from(2);
    };
    let text = match read(path) {
        Ok(t) => t,
        Err(c) => return c,
    };
    let c = checkers::parse_only(path, &text);
    let stem = std::path::Path::new(path).file_stem().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
    // A reader that stops early (`| head`) is not an error.
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    let name = c.module.name.as_ref().map(|q| q.dotted()).unwrap_or_else(|| stem.clone());
    let sibling = checkers::doc::siblings(std::path::Path::new(path), &name);
    for l in checkers::doc::lines(&text, &c.module, &stem, &sibling) {
        if writeln!(out, "{l}").is_err() {
            break;
        }
    }
    if c.errors() > 0 {
        eprint!("{}", c.report());
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// `ckc doc --std`: every standard-library module's documentation, one
/// after another (for links to it from pages outside it, #642 c).
fn doc_std() -> ExitCode {
    let dir = match checkers::elab::stdlib::dir() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    // Every module, those in subdirectories too (`std.collection.list`).
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    for name in checkers::elab::stdlib::modules() {
        let f = dir.join(name.trim_start_matches("std.").replace('.', "/")).with_extension("ck");
        let Ok(text) = std::fs::read_to_string(&f) else { continue };
        let path = f.display().to_string();
        let c = checkers::parse_only(&path, &text);
        for l in checkers::doc::lines(&text, &c.module, &name, &checkers::elab::stdlib::std_sibling_text) {
            if writeln!(out, "{l}").is_err() {
                return ExitCode::SUCCESS;
            }
        }
    }
    ExitCode::SUCCESS
}

fn parse(args: &[String]) -> ExitCode {
    let [path] = args else {
        eprintln!("error: `parse` takes exactly one file\n\n{USAGE}");
        return ExitCode::from(2);
    };
    let text = match read(path) {
        Ok(t) => t,
        Err(c) => return c,
    };
    let c = checkers::check(path, &text);
    print!("{}", checkers::syntax::print::module(&c.module));
    if !c.diags.is_empty() {
        eprint!("{}", c.report());
    }
    if c.errors() > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
