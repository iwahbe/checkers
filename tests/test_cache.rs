//! What `checkers test` keeps between runs (SPEC §15.7, §17): a test that
//! passed isn't run again while nothing it depends on changed; a failure's
//! case is tried first next time; `--seed` and `--iterations` run every
//! test. Each scenario is a package of its own in a temporary directory.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

/// `checkers`, built once for these tests.
fn tool() -> &'static Path {
    static TOOL: OnceLock<PathBuf> = OnceLock::new();
    TOOL.get_or_init(|| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let exe = std::env::temp_dir().join(format!("checkers-test-cache-{}-tool", std::process::id()));
        let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
            .args(["build", "tools/checkers.ck", "-o"])
            .arg(&exe)
            .current_dir(root)
            .env("CHECKERS_NO_CACHE", "1")
            .output()
            .expect("run ckc");
        assert!(out.status.success(), "building checkers: {}", String::from_utf8_lossy(&out.stderr));
        exe
    })
}

struct Package(PathBuf);

impl Package {
    fn new(name: &str) -> Package {
        let root = std::env::temp_dir().join(format!("checkers-test-cache-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        Package(root)
    }

    fn write(&self, rel: &str, text: &str) {
        let p = self.0.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }

    /// `checkers test ARGS` in the package: its standard output and exit code.
    fn test(&self, args: &[&str]) -> (String, i32) {
        let out = Command::new(tool())
            .arg("test")
            .args(args)
            .current_dir(&self.0)
            .env("CKC", env!("CARGO_BIN_EXE_ckc"))
            .output()
            .expect("run checkers");
        (String::from_utf8_lossy(&out.stdout).into_owned(), out.status.code().unwrap_or(-1))
    }
}

impl Drop for Package {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const MODULE: &str = "module props

fn double x -> y : x~Int, y~Int
    x + x

fn small x -> y : x~Int, y~Bool
    x < 10

test doubles x -> ok : x~Int, ok~Bool, ok
    double x - x == x

test stays_small x -> ok : x~Nat, ok~Bool, ok
    small x
";

/// The line of `out` about test `name`.
fn line<'a>(out: &'a str, name: &str) -> &'a str {
    out.lines().find(|l| l.contains(&format!(": {name}"))).unwrap_or_else(|| panic!("no line for {name} in:\n{out}"))
}

#[test]
fn passes_are_kept_until_what_they_depend_on_changes() {
    let p = Package::new("kept");
    p.write("props.ck", MODULE);
    let (out, code) = p.test(&[]);
    assert_eq!(code, 1, "{out}");
    assert!(line(&out, "doubles").starts_with("ok") && !line(&out, "doubles").contains("passed before"), "{out}");
    assert!(line(&out, "stays_small").starts_with("FAIL"), "{out}");
    let first_input = out.lines().find(|l| l.contains("input:")).unwrap().to_string();

    // Nothing changed: the pass is kept; the failure's case runs first, and
    // fails again, with the same input and the first run's seed.
    let seed = out.lines().find(|l| l.contains("seed:")).unwrap().to_string();
    let (again, code) = p.test(&[]);
    assert_eq!(code, 1, "{again}");
    assert!(line(&again, "doubles").contains("passed before"), "{again}");
    assert!(again.contains(&first_input), "{again}");
    assert!(again.contains(&seed), "{again}");

    // `--iterations` and `--seed` run every test.
    let (forced, _) = p.test(&["--iterations", "7"]);
    assert!(!line(&forced, "doubles").contains("passed before"), "{forced}");
    let (seeded, _) = p.test(&["--seed", "3"]);
    assert!(!line(&seeded, "doubles").contains("passed before"), "{seeded}");
    // A pass found with them isn't kept: the next run is still kept from
    // the first.
    let (after, _) = p.test(&[]);
    assert!(line(&after, "doubles").contains("passed before"), "{after}");

    // A change to what `stays_small` uses: it runs again (its kept case
    // first) and passes; `doubles` doesn't depend on it.
    p.write("props.ck", &MODULE.replace("x < 10", "x >= 0"));
    let (fixed, code) = p.test(&[]);
    assert_eq!(code, 0, "{fixed}");
    assert!(line(&fixed, "doubles").contains("passed before"), "{fixed}");
    assert!(line(&fixed, "stays_small").starts_with("ok") && !line(&fixed, "stays_small").contains("passed before"), "{fixed}");
    let (kept, _) = p.test(&[]);
    assert!(line(&kept, "stays_small").contains("passed before"), "{kept}");

    // A change to `double`: `doubles` runs again.
    p.write("props.ck", &MODULE.replace("x < 10", "x >= 0").replace("x + x", "2 * x"));
    let (changed, _) = p.test(&[]);
    assert!(!line(&changed, "doubles").contains("passed before"), "{changed}");
    assert!(line(&changed, "stays_small").contains("passed before"), "{changed}");
}

#[test]
fn a_package_is_every_module_with_tests() {
    let p = Package::new("package");
    p.write("main.ck", "module main\n\nimport geo.shape\n\ntest uses -> ok : ok~Bool, ok\n    shape.area 2 == 4\n");
    p.write("geo/shape.ck", "module geo.shape\n\nexport fn area s -> a : s~Int, a~Int\n    s * s\n\ntest squares s -> ok : s~Int, ok~Bool, ok\n    area s >= 0\n");
    p.write("notes/none.ck", "module notes.none\n\nexport fn f x -> y : x~Int, y~Int\n    x\n");
    let (out, code) = p.test(&[]);
    assert_eq!(code, 0, "{out}");
    assert!(line(&out, "squares").contains("geo/shape.ck"), "{out}");
    assert!(line(&out, "uses").contains("main.ck"), "{out}");
    assert!(out.ends_with("2 passed, 0 failed\n"), "{out}");
    // Only the files named.
    let (one, _) = p.test(&["geo/shape.ck"]);
    assert!(one.ends_with("1 passed, 0 failed\n"), "{one}");
}
