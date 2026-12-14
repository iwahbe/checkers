//! Sockets (`std.net`, SPEC §8.4): what needs the program's limits set from
//! outside it.

use std::path::Path;
use std::process::Command;

/// Out of descriptors, `connect` and `accept` give `Exhausted`, and the
/// program carries on: it closes what it holds and runs out again
/// (tests/net/exhausted.ck), under a limit of 128 open descriptors.
#[test]
fn running_out_of_descriptors_is_an_error() {
    let exe = std::env::temp_dir().join(format!("checkers-net-exhausted-{}", std::process::id()));
    let built = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", "tests/net/exhausted.ck", "-o"])
        .arg(&exe)
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")))
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let out = Command::new("sh").args(["-c", "ulimit -n 128 && exec \"$0\""]).arg(&exe).output().expect("run the program");
    let _ = std::fs::remove_file(&exe);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "stopped by: Exhausted\nagain, stopped by: Exhausted\nstill running\n",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.status.success());
}
