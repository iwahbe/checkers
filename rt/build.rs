//! The runtime's identity: which build of it a library is.
//!
//! `ckc` links programs with this crate's static library, `libcheckers_rt.a`,
//! which Cargo builds beside the copy linked into `ckc` itself, in a place
//! that differs between Cargo versions (`deps/`, or since Cargo 1.100
//! `build/checkers_rt/<hash>/out/`) and keeps older copies around. So that
//! `ckc` links the one built with it and never another (#1488), both carry
//! an identity: a digest of everything the runtime is built from (its
//! sources, the lock file, the target, the profile, the compiler). It is
//! `BUILD` in the crate, and the name of a symbol in the library
//! (`ck_runtime_<digest>`), so `ckc` reads it from the archive's symbol
//! table, not from the whole archive.
//!
//! The build script's own `OUT_DIR` is recorded too (`BUILD_OUT_DIR`): the
//! library is built beside it, so `ckc` looks there.

use std::hash::Hasher;
use std::path::{Path, PathBuf};

fn main() {
    let dir = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let lock = dir.join("../Cargo.lock");
    for p in ["src", "Cargo.toml", "build.rs"] {
        println!("cargo:rerun-if-changed={p}");
    }
    println!("cargo:rerun-if-changed={}", lock.display());
    // Every `DefaultHasher::new()` is the same: the same inputs, with the
    // same compiler, give the same digest.
    let mut h = std::hash::DefaultHasher::new();
    let mut files = Vec::new();
    walk(&dir.join("src"), &mut files);
    files.sort();
    files.push(dir.join("Cargo.toml"));
    files.push(dir.join("build.rs"));
    files.push(lock);
    for f in &files {
        h.write(f.strip_prefix(&dir).unwrap_or(f).to_string_lossy().as_bytes());
        h.write_u8(0);
        // The lock file is absent when the runtime is built on its own.
        let bytes = std::fs::read(f).unwrap_or_default();
        h.write_usize(bytes.len());
        h.write(&bytes);
    }
    for k in ["TARGET", "PROFILE", "OPT_LEVEL", "DEBUG", "CARGO_ENCODED_RUSTFLAGS", "CARGO_PKG_VERSION"] {
        h.write(k.as_bytes());
        h.write_u8(0);
        h.write(std::env::var(k).unwrap_or_default().as_bytes());
        h.write_u8(0);
    }
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    if let Ok(out) = std::process::Command::new(rustc).arg("-vV").output() {
        h.write(&out.stdout);
    }
    let id = h.finish();
    let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    println!("cargo:rustc-env=CHECKERS_RT_BUILD={id:016x}");
    println!("cargo:rustc-env=CHECKERS_RT_OUT_DIR={}", out.display());
    // The symbol naming the identity, in the library's symbol table.
    let code = format!(
        "/// This build's identity, as a symbol in the static library's symbol table.\n\
         #[no_mangle]\n\
         #[used]\n\
         #[allow(non_upper_case_globals)]\n\
         pub static ck_runtime_{id:016x}: u8 = 0;\n"
    );
    std::fs::write(out.join("build_id.rs"), code).unwrap();
}

fn walk(dir: &Path, files: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            walk(&p, files);
        } else {
            files.push(p);
        }
    }
}
