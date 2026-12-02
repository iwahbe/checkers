//! Verify the standard-library HPACK module through the same compiler its users run.
use std::process::Command;

#[test]
fn hpack_contracts_and_wire_examples() {
    let output = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args([
            "check",
            "--deny-warnings",
            "tests/hpack/verification.ck",
            "tests/hpack/main.ck",
        ])
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
