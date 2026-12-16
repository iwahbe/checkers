//! `ckc`'s start-up: what every run pays, a proof or not.

/// With Z3 linked in, the C++ standard library is too (`build.rs`): `ckc`
/// loads no `libstdc++.so`, whose loading was half of what Z3 added to
/// every run.
#[cfg(static_libstdcxx)]
#[test]
fn ckc_loads_no_shared_cxx_library() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_ckc"))
        .arg("--help")
        // glibc's dynamic loader lists each library it loads.
        .env("LD_DEBUG", "libs")
        .output()
        .expect("run ckc");
    assert!(out.status.success());
    let log = String::from_utf8_lossy(&out.stderr);
    assert!(log.contains("libc.so"), "LD_DEBUG listed nothing:\n{log}");
    assert!(!log.contains("libstdc++"), "ckc loads libstdc++:\n{log}");
}
