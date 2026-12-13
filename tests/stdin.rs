//! Standard input that can't be read (SPEC §13.4): `terminal.read_line`
//! gives the operating system's error, which a golden run case can't show,
//! its input being a pipe.

use std::process::{Command, Stdio};

#[test]
fn a_failed_read_of_standard_input_is_an_error() {
    // A directory opens for reading, but reading it fails.
    let dir = std::fs::File::open(env!("CARGO_MANIFEST_DIR")).unwrap();
    let exe = std::env::temp_dir().join(format!("checkers-stdin-{}", std::process::id()));
    let built = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", "tests/run/terminal_lines.ck", "-o"])
        .arg(&exe)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let out = Command::new(&exe).stdin(Stdio::from(dir)).output().expect("run the program");
    let _ = std::fs::remove_file(&exe);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "read failed: Is a directory\n");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    assert!(out.status.success());
}
