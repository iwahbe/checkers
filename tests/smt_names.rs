//! The names a query gives what it derives from the program (a
//! specialized instance of a function applied to a known function, a
//! membership predicate, a type constructor's sort) are made of
//! qualified names and structure, never of definitions' numbers: an
//! unrelated declaration, in the program or in the standard library,
//! renumbers definitions but changes no query. Z3's search depends on
//! names, so the work a proof takes doesn't move when unrelated code does.

use std::path::{Path, PathBuf};
use std::process::Command;

/// The program: a function applied to a lambda in a lemma, so a query names
/// a specialized instance of `fm` for that lambda.
const PROGRAM: &str = "\
fn one x -> r : x~Int, r~List Int
    [x]

fn fm k xs -> r : k~(Int -> List Int), xs~List Int, r~List Int
    match xs
        []        -> []
        x :: rest -> k x ++ fm k rest

lemma fm_one xs : xs~List Int
    ensures fm (\\x -> one x) xs == xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have fm_one rest
";

/// A copy of the standard library, and a directory for a program.
fn scratch(name: &str) -> (PathBuf, PathBuf) {
    let dir = std::env::temp_dir().join(format!("checkers-smt-names-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let (std_dir, prog) = (dir.join("std"), dir.join("prog"));
    std::fs::create_dir_all(&std_dir).unwrap();
    std::fs::create_dir_all(&prog).unwrap();
    copy_std(&Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib"), &std_dir);
    (std_dir, prog)
}

/// The standard library's files under `src`, its subdirectories too
/// (`collection/`), copied to `to`; not `.checkers/`, the cache.
fn copy_std(src: &Path, to: &Path) {
    for e in std::fs::read_dir(src).unwrap() {
        let e = e.unwrap();
        let path = e.path();
        if path.is_file() {
            std::fs::copy(&path, to.join(e.file_name())).unwrap();
        } else if path.is_dir() && !e.file_name().to_string_lossy().starts_with('.') {
            std::fs::create_dir_all(to.join(e.file_name())).unwrap();
            copy_std(&path, &to.join(e.file_name()));
        }
    }
}

/// The queries checking `source` asks (the standard library's too), in
/// order, without the lines saying where each obligation is (which an
/// added declaration moves).
/// They must mention `named`.
fn queries(std_dir: &Path, prog: &Path, source: &str, named: &str) -> String {
    std::fs::write(prog.join("names.ck"), source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["check", "--no-cache", "names.ck"])
        .current_dir(prog)
        .env("CHECKERS_STD", std_dir)
        .env("CHECKERS_SMT_DUMP", "1")
        .output()
        .expect("run ckc");
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(out.status.success(), "{err}");
    assert!(err.contains("names.ck: 0 errors, 0 warnings"), "{err}");
    let mut kept = String::new();
    for l in err.lines().filter(|l| !l.starts_with(";; ──") && !l.starts_with("names.ck:")) {
        kept += l;
        kept.push('\n');
    }
    assert!(kept.contains(named), "no `{named}` in the queries:\n{kept}");
    kept
}

#[test]
fn a_declaration_in_the_program_renames_nothing() {
    let (std_dir, prog) = scratch("program");
    let before = queries(&std_dir, &prog, &format!("module names\n\n{PROGRAM}"), "names.fm[");
    let after = queries(&std_dir, &prog, &format!("module names\n\nfn unrelated -> r : r~Int\n    0\n\n{PROGRAM}"), "names.fm[");
    assert!(before == after, "an unrelated declaration changed the queries:\n{before}\n── after ──\n{after}");
}

#[test]
fn a_declaration_in_std_renames_nothing() {
    let (std_dir, prog) = scratch("std");
    let source = format!("module names\n\n{PROGRAM}");
    let before = queries(&std_dir, &prog, &source, "names.fm[");
    let core = std_dir.join("core.ck");
    let mut s = std::fs::read_to_string(&core).unwrap();
    // Before every other declaration, so every definition, type and
    // constructor after them is numbered differently.
    let at = s.find("\nexport ").expect("a declaration in std.core");
    s.insert_str(at, "\nexport enum UnrelatedInStd a : a~Type\n    Unrelated x : x~a\n\nexport fn unrelated_in_std -> r : r~Int\n    0\n");
    std::fs::write(&core, s).unwrap();
    let after = queries(&std_dir, &prog, &source, "names.fm[");
    assert!(before == after, "an unrelated declaration in std changed the queries:\n{before}\n── after ──\n{after}");
}

/// A type nothing in a lemma fixes (the error type of `\v -> Ok v`) is a
/// sort of its own, named by the declaration whose unknown it is: another
/// declaration's unknowns, before it, don't rename it.
const UNFIXED: &str = "\
lemma by_have vs : vs~List Int
    ensures len (list.map (\\v -> Ok v) vs) == len vs
    proof
        match vs
            []        -> auto
            _ :: rest -> have by_have rest
";

#[test]
fn unknowns_before_rename_no_unfixed_type() {
    let (std_dir, prog) = scratch("unfixed");
    let before = queries(&std_dir, &prog, &format!("module names\n\nimport std.collection.list\n\n{UNFIXED}"), "|#?names.by_have.");
    let unrelated = "fn unrelated vs -> r : vs~List Int, r~Int\n    len (list.map (\\v -> [v]) vs)\n\n";
    let after = queries(&std_dir, &prog, &format!("module names\n\nimport std.collection.list\n\n{unrelated}{UNFIXED}"), "|#?names.by_have.");
    assert!(before == after, "an unrelated declaration changed the queries:\n{before}\n── after ──\n{after}");
}
