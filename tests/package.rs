//! The release package works on its own (#1490): laid out as the release
//! workflow lays it out (`scripts/package.sh`), it builds and runs a
//! program and runs a module's tests with nothing of the source tree
//! reachable (`scripts/package_smoke.sh`). Its `ckc` links the runtime
//! library in the package, the only one an installed `ckc` looks for
//! (SPEC §14, *Runtime*), so a package without one can't build anything.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

/// A new, empty directory of this test's.
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("checkers-package-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// The runtime library built with this build's `ckc`: the
/// `libcheckers_rt*.a` beside it or where Cargo built the runtime (in
/// either of Cargo's layouts) whose symbol table names this build.
fn runtime_library() -> PathBuf {
    let symbol = format!("ck_runtime_{}", checkers_rt::BUILD);
    let ckc_dir = Path::new(env!("CARGO_BIN_EXE_ckc")).parent().unwrap();
    let mut dirs = vec![ckc_dir.to_path_buf(), ckc_dir.join("deps")];
    let out = Path::new(checkers_rt::BUILD_OUT_DIR);
    if let Some(builds) = out.parent().and_then(Path::parent) {
        dirs.extend(std::fs::read_dir(builds).into_iter().flatten().flatten().map(|e| e.path().join("out")));
    }
    for d in &dirs {
        for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
            let name = e.file_name().to_string_lossy().into_owned();
            if name.starts_with("libcheckers_rt") && name.ends_with(".a") {
                let bytes = std::fs::read(e.path()).unwrap();
                if bytes.windows(symbol.len()).any(|w| w == symbol.as_bytes()) {
                    return e.path();
                }
            }
        }
    }
    panic!("no runtime library defining `{symbol}` in {dirs:?}");
}

/// `checkers`, built from tools/checkers.ck by this build's `ckc`.
fn build_tool(dir: &Path) -> PathBuf {
    let exe = dir.join("checkers");
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .env("CHECKERS_NO_CACHE", "1")
        .env("CHECKERS_STD", Path::new(ROOT).join("stdlib"))
        .env_remove("CHECKERS_RT_LIB")
        .args(["build", "tools/checkers.ck", "-o"])
        .arg(&exe)
        .current_dir(ROOT)
        .output()
        .unwrap();
    assert!(out.status.success(), "building checkers: {}", text(&out.stderr));
    exe
}

/// `scripts/package.sh` making the package `pkg`.
fn package(pkg: &Path, ckc: &Path, tool: &Path, rt: &Path) -> Output {
    Command::new(Path::new(ROOT).join("scripts/package.sh"))
        .arg(pkg)
        .arg(ckc)
        .arg(tool)
        .arg(rt)
        .output()
        .unwrap()
}

/// `scripts/package_smoke.sh` on the package `pkg`.
fn smoke(pkg: &Path) -> Output {
    Command::new(Path::new(ROOT).join("scripts/package_smoke.sh")).arg(pkg).output().unwrap()
}

#[test]
fn package_builds_and_runs_on_its_own() {
    let dir = scratch("whole");
    let tool = build_tool(&dir);
    let pkg = dir.join("checkers-package");
    let made = package(&pkg, Path::new(env!("CARGO_BIN_EXE_ckc")), &tool, &runtime_library());
    assert!(made.status.success(), "{}", text(&made.stderr));
    for f in ["bin/ckc", "bin/checkers", "lib/checkers/std/prelude.ck", "lib/checkers/libcheckers_rt.a", "README.md", "SPEC.md"] {
        assert!(pkg.join(f).is_file(), "the package has no {f}");
    }
    let out = smoke(&pkg);
    assert!(out.status.success(), "{}{}", text(&out.stdout), text(&out.stderr));
    assert_eq!(
        text(&out.stdout),
        "$ checkers run wc.ck words.txt\n2 3 14 words.txt\n$ checkers test wc.ck\nok    wc.ck: counts_a_file\n1 passed, 0 failed\n"
    );

    // Without its runtime library, the package's `ckc` looks for no other:
    // building is an error that says where it looked.
    std::fs::remove_file(pkg.join("lib/checkers/libcheckers_rt.a")).unwrap();
    let out = smoke(&pkg);
    let err = text(&out.stderr);
    assert!(!out.status.success(), "{}", text(&out.stdout));
    let lib = pkg.join("lib/checkers").canonicalize().unwrap();
    assert!(
        err.contains(&format!(
            "the runtime library (libcheckers_rt.a) was not found in `{}`; install Checkers again, or set CHECKERS_RT_LIB to the library's path",
            lib.display()
        )),
        "{err}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn package_into_existing_directory_is_refused() {
    let dir = scratch("exists");
    let out = package(&dir, Path::new("ckc"), Path::new("checkers"), Path::new("lib.a"));
    assert!(!out.status.success());
    assert!(text(&out.stderr).ends_with(&format!("scripts/package.sh: {} already exists\n", dir.display())), "{}", text(&out.stderr));
    let _ = std::fs::remove_dir_all(&dir);
}
