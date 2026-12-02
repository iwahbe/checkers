//! Command-line arguments that aren't UTF-8 (SPEC §13.4, §15.1), which a
//! golden run case can't give: its `.args` file is text. A program gets
//! each argument's bytes as they are; `ckc`'s own must be UTF-8.

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::process::Command;

fn ckc() -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_ckc"));
    c.current_dir(env!("CARGO_MANIFEST_DIR")).env("CHECKERS_NO_CACHE", "1");
    c
}

fn not_utf8() -> &'static OsStr {
    OsStr::from_bytes(b"b\xffc")
}

/// What the program prints for the arguments `a` and `b\xffc`.
const PRINTED: &str = "[b\"a\", b\"b\\xffc\"]\n";

#[test]
fn ckc_run_gives_the_program_the_bytes() {
    let out = ckc().args(["run", "tests/run/print_args.ck", "a"]).arg(not_utf8()).output().expect("run ckc");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    assert_eq!(String::from_utf8_lossy(&out.stdout), PRINTED);
    assert!(out.status.success());
}

#[test]
fn a_built_program_gets_the_bytes() {
    let dir = std::env::temp_dir().join(format!("checkers-args-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("print_args");
    let built = ckc().args(["build", "tests/run/print_args.ck", "-o"]).arg(&exe).output().expect("run ckc");
    assert_eq!(String::from_utf8_lossy(&built.stderr), "");
    assert!(built.status.success());
    let out = Command::new(&exe).arg("a").arg(not_utf8()).output().expect("run the program");
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    assert_eq!(String::from_utf8_lossy(&out.stdout), PRINTED);
    assert!(out.status.success());
}

#[test]
fn a_file_name_that_isnt_utf8_is_an_error() {
    let out = ckc().arg("check").arg(OsStr::from_bytes(b"x\xff.ck")).output().expect("run ckc");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "error: argument `x\\xff.ck` isn't UTF-8\n");
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn an_option_that_isnt_utf8_is_an_error() {
    let out = ckc()
        .args(["run", "--threads"])
        .arg(OsStr::from_bytes(b"\xff"))
        .args(["tests/run/print_args.ck", "a"])
        .output()
        .expect("run ckc");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "error: argument `\\xff` isn't UTF-8\n");
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn a_program_reports_an_argument_that_isnt_utf8() {
    // `wc` reports it as it does a file it can't count, and counts the rest.
    let file = std::env::temp_dir().join(format!("checkers-args-wc-{}", std::process::id()));
    std::fs::write(&file, "one two\n").unwrap();
    let out = ckc().args(["run", "examples/wc.ck"]).arg(not_utf8()).arg(&file).output().expect("run ckc");
    std::fs::remove_file(&file).ok();
    assert_eq!(String::from_utf8_lossy(&out.stdout), format!("1 2 8 {}\n", file.display()));
    assert_eq!(String::from_utf8_lossy(&out.stderr), "wc: the argument b\"b\\xffc\" isn't UTF-8\n");
    assert_eq!(out.status.code(), Some(1));
}
