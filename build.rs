//! The C++ standard library Z3 needs.
//!
//! `z3-sys` links it as a shared library. Loading `libstdc++.so` at start-up
//! (finding it, mapping it, binding Z3's references to it, running its
//! initialisers) was about half of what Z3 added to every run of `ckc`, a
//! proof or not: 0.5 ms of a 4.5 ms `ckc --help` (#1403). `.cargo/config.toml`
//! sets `CXXSTDLIB` empty, so `z3-sys` leaves the choice here: on Linux, with
//! Z3 linked in (`static-z3`), the static `libstdc++.a` when the C++ compiler
//! has one, else the shared one. macOS keeps the shared `libc++`, which is
//! in the system's shared cache and costs nothing to load.
//!
//! A `CXXSTDLIB` set by the builder is `z3-sys`'s to honour, as before.

use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=CXXSTDLIB");
    println!("cargo:rerun-if-env-changed=CXX");
    // Set when the static library is linked: `tests/startup.rs` checks it.
    println!("cargo:rustc-check-cfg=cfg(static_libstdcxx)");
    if std::env::var("CXXSTDLIB").map_or(true, |s| !s.is_empty()) {
        return;
    }
    // Without `static-z3`, a shared libz3 names its own C++ library.
    if std::env::var_os("CARGO_FEATURE_STATIC_Z3").is_none() {
        return;
    }
    let os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    if os == "macos" || os == "ios" || os.ends_with("bsd") {
        println!("cargo:rustc-link-arg=-lc++");
        return;
    }
    // After every other library (`rustc-link-arg`s come last), so Z3's
    // references to it are all known when the archive is searched. These
    // apply to this package's binaries and tests; a doc test would link
    // without them.
    match static_libstdcxx() {
        Some(archive) => {
            println!("cargo:rustc-link-arg={}", archive.display());
            println!("cargo:rustc-cfg=static_libstdcxx");
        }
        None => println!("cargo:rustc-link-arg=-lstdc++"),
    }
}

/// The C++ compiler's `libstdc++.a`, if it has one (some distributions
/// package it apart, Fedora's `libstdc++-static`).
fn static_libstdcxx() -> Option<PathBuf> {
    let cxx = std::env::var("CXX").unwrap_or_else(|_| "c++".into());
    let out = Command::new(cxx).arg("-print-file-name=libstdc++.a").output().ok()?;
    // A compiler without it prints the name back, not a path.
    let path = PathBuf::from(String::from_utf8(out.stdout).ok()?.trim());
    (out.status.success() && path.is_absolute() && path.is_file()).then_some(path)
}
