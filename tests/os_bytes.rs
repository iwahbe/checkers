//! What the operating system gives and takes is bytes (SPEC §13.4): a name,
//! a path, an environment variable and a program's arguments that aren't
//! UTF-8 reach a program, and go back to the operating system, exactly. A
//! golden run case can't give them: its `.args` and `.env` files are text.
//!
//! macOS's file systems (APFS, HFS+) refuse a file name that isn't UTF-8:
//! creating one fails with EILSEQ, "Illegal byte sequence". There, a test
//! that needs such a file can't run (each says so with `ignore`), and
//! `a_file_is_written_at_the_path_it_is_given` shows instead that a program
//! asking for one gets the operating system's refusal as a value: the name
//! reached it as its bytes, where a name decoded with replacement characters
//! would have been accepted. Arguments and environment variables that aren't
//! UTF-8 exist on every platform.

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn ckc() -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_ckc"));
    c.current_dir(env!("CARGO_MANIFEST_DIR")).env("CHECKERS_NO_CACHE", "1");
    c
}

fn os(b: &[u8]) -> &OsStr {
    OsStr::from_bytes(b)
}

/// A new empty directory for one test.
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("checkers-os-bytes-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// A case of `tests/run/` built with `ckc build` (once), to run with these
/// arguments.
fn run(case: &str, args: &[&[u8]]) -> Command {
    static BUILT: std::sync::Mutex<Vec<(String, PathBuf)>> = std::sync::Mutex::new(Vec::new());
    let exe = {
        let mut built = BUILT.lock().unwrap();
        match built.iter().find(|(c, _)| c == case) {
            Some((_, exe)) => exe.clone(),
            None => {
                let exe = scratch(&format!("built-{case}")).join(case);
                let out = ckc().args(["build", &format!("tests/run/{case}.ck"), "-o"]).arg(&exe).output().expect("run ckc");
                assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
                built.push((case.to_string(), exe.clone()));
                exe
            }
        }
    };
    let mut c = Command::new(exe);
    c.current_dir(env!("CARGO_MANIFEST_DIR")).env("CHECKERS_THREADS", "1");
    for a in args {
        c.arg(os(a));
    }
    c
}

fn succeeded(out: &Output) -> Vec<u8> {
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    assert!(out.status.success(), "{:?}", out.status);
    out.stdout.clone()
}

#[test]
fn a_file_is_written_at_the_path_it_is_given() {
    let dir = scratch("write");
    let mut path = dir.as_os_str().as_bytes().to_vec();
    path.extend_from_slice(b"/a\xff");
    let out = run("os_write", &[&path]).output().expect("run the program");
    let written: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().file_name()).collect();
    let contents = std::fs::read(os(&path));
    std::fs::remove_dir_all(&dir).ok();
    let shown = format!("b\"{}/a\\xff\"", dir.display());
    if cfg!(target_os = "macos") {
        // The file system refuses the name, and nothing is created.
        assert_eq!(String::from_utf8_lossy(&succeeded(&out)), format!("{shown}: Illegal byte sequence\n"));
        assert!(written.is_empty(), "{written:?}");
    } else {
        assert_eq!(String::from_utf8_lossy(&succeeded(&out)), format!("{shown}: written\n"));
        assert_eq!(written, [os(b"a\xff")]);
        assert_eq!(contents.unwrap(), b"x");
    }
}

#[test]
#[cfg_attr(target_os = "macos", ignore = "macOS's file systems refuse a name that isn't UTF-8")]
fn a_name_files_list_gives_names_its_file() {
    let dir = scratch("names");
    std::fs::write(dir.join(os(b"a\xff")), "one").unwrap();
    std::fs::write(dir.join(os(b"a\xfe")), "two").unwrap();
    let out = run("os_names", &[dir.as_os_str().as_bytes()]).output().expect("run the program");
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(
        String::from_utf8_lossy(&succeeded(&out)),
        "b\"a\\xfe\": Ok b\"two\"\nb\"a\\xff\": Ok b\"one\"\n"
    );
}

#[test]
#[cfg_attr(target_os = "macos", ignore = "macOS's file systems refuse a name that isn't UTF-8")]
fn a_path_given_as_an_argument_is_read() {
    let dir = scratch("path");
    let mut sub = dir.as_os_str().as_bytes().to_vec();
    sub.extend_from_slice(b"/d\xff");
    std::fs::create_dir(os(&sub)).unwrap();
    std::fs::write(Path::new(os(&sub)).join("f"), "x").unwrap();
    let out = run("os_names", &[&sub]).output().expect("run the program");
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(String::from_utf8_lossy(&succeeded(&out)), "b\"f\": Ok b\"x\"\n");
}

#[test]
fn an_environment_variable_is_its_bytes() {
    let out = run("os_env", &[b"CHECKERS_TEST_VALUE"]).env("CHECKERS_TEST_VALUE", os(b"a\xffb")).output().expect("run the program");
    assert_eq!(String::from_utf8_lossy(&succeeded(&out)), "Some b\"a\\xffb\"\n");
    // A name that isn't UTF-8 too.
    let out = run("os_env", &[b"N\xff"]).env(os(b"N\xff"), "v").output().expect("run the program");
    assert_eq!(String::from_utf8_lossy(&succeeded(&out)), "Some b\"v\"\n");
    // One that can't be set is not set.
    let out = run("os_env", &[b"A=B"]).env("A=B", "v").output();
    if let Ok(out) = out {
        assert_eq!(String::from_utf8_lossy(&succeeded(&out)), "None\n");
    }
}

#[test]
fn a_program_and_its_arguments_are_passed_on_as_they_are() {
    let out = run("os_exec", &[b"printf", b"%s", b"a\xffb"]).output().expect("run the program");
    assert_eq!(succeeded(&out), b"b\"a\\xffb\"\n");
}

#[test]
#[cfg_attr(target_os = "macos", ignore = "macOS's file systems refuse a name that isn't UTF-8")]
fn a_program_whose_path_isnt_utf8_is_run() {
    let dir = scratch("program");
    let mut program = dir.as_os_str().as_bytes().to_vec();
    program.extend_from_slice(b"/p\xff");
    std::fs::write(os(&program), "#!/bin/sh\nprintf %s \"$1\"\n").unwrap();
    std::fs::set_permissions(os(&program), std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    let out = run("os_exec", &[&program, b"x\xfe"]).output().expect("run the program");
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(succeeded(&out), b"b\"x\\xfe\"\n");
}

#[test]
#[cfg_attr(target_os = "macos", ignore = "macOS's file systems refuse a name that isn't UTF-8")]
fn the_executable_path_is_its_bytes() {
    let dir = scratch("exe");
    // `ckc`'s own arguments are UTF-8 (§15.1): the executable is renamed.
    let plain = dir.join("p");
    let built = ckc().args(["build", "tests/run/os_executable.ck", "-o"]).arg(&plain).output().expect("run ckc");
    assert_eq!(String::from_utf8_lossy(&built.stderr), "");
    assert!(built.status.success());
    let exe = dir.join(os(b"p\xff"));
    std::fs::rename(&plain, &exe).unwrap();
    let out = Command::new(&exe).output().expect("run the program");
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(String::from_utf8_lossy(&succeeded(&out)), "b\"p\\xff\"\n");
}

/// `checkers`, built once for the tests that use it.
fn checkers() -> &'static Path {
    static BUILT: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    BUILT.get_or_init(|| {
        let exe = scratch("tool").join("checkers");
        let built = ckc().args(["build", "tools/checkers.ck", "-o"]).arg(&exe).output().expect("run ckc");
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        exe
    })
}

#[test]
fn checkers_run_passes_a_programs_arguments_on() {
    let out = Command::new(checkers())
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("CKC", env!("CARGO_BIN_EXE_ckc"))
        .env("CHECKERS_NO_CACHE", "1")
        .args(["run", "tests/run/print_args.ck", "a"])
        .arg(os(b"b\xffc"))
        .output()
        .expect("run checkers");
    assert_eq!(String::from_utf8_lossy(&succeeded(&out)), "[b\"a\", b\"b\\xffc\"]\n");
}

#[test]
fn checkers_fmt_reports_a_file_it_cant_read_by_its_name() {
    // A name that isn't UTF-8 and names no file: on macOS, no file can have it.
    // macOS's words for that aren't known here (it may say the name itself is
    // refused), so there only the name is compared.
    let dir = scratch("fmt-missing");
    let file = dir.join(os(b"x\xff.ck"));
    let out = Command::new(checkers()).arg("fmt").arg(&file).output().expect("run checkers");
    std::fs::remove_dir_all(&dir).ok();
    let mut named = file.as_os_str().as_bytes().to_vec();
    named.extend_from_slice(b": ");
    assert!(
        out.stderr.starts_with(&named) && out.stderr.ends_with(b"\n") && out.stderr.iter().filter(|&&b| b == b'\n').count() == 1,
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    if !cfg!(target_os = "macos") {
        named.extend_from_slice(b"No such file or directory\n");
        assert_eq!(String::from_utf8_lossy(&out.stderr), String::from_utf8_lossy(&named));
    }
    assert_eq!(out.status.code(), Some(1));
}

#[test]
#[cfg_attr(target_os = "macos", ignore = "macOS's file systems refuse a name that isn't UTF-8")]
fn checkers_fmt_formats_a_file_whatever_its_name() {
    let dir = scratch("fmt");
    let file = dir.join(os(b"x\xff.ck"));
    std::fs::write(&file, "module x\n\n\n\nlet a = 1\n").unwrap();
    let check = Command::new(checkers()).arg("fmt").arg("--check").arg(&dir).output().expect("run checkers");
    let mut listed = file.as_os_str().as_bytes().to_vec();
    listed.push(b'\n');
    assert_eq!(check.stdout, listed);
    assert_eq!(check.status.code(), Some(1));
    let out = Command::new(checkers()).arg("fmt").arg(&dir).output().expect("run checkers");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    assert!(out.status.success());
    assert_eq!(std::fs::read_to_string(&file).unwrap(), "module x\n\nlet a = 1\n");
    std::fs::remove_dir_all(&dir).ok();
}
