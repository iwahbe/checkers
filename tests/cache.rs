//! Z3's answers are cached (#591): a second check reuses them, an entry
//! whose query doesn't match exactly is ignored, and `--no-cache` neither
//! reads nor writes the cache. Verified modules are remembered (#628): a
//! module is not verified again while nothing it depends on has changed:
//! its text, its imports, and the modules of the instances it uses.
//! `CHECKERS_STD_CACHE` keeps the standard library's apart, with
//! `--no-cache` too. The counts are read from `CHECKERS_CACHE_STATS=1`'s
//! lines on standard error.

use std::path::{Path, PathBuf};
use std::process::Command;

/// `ckc ARGS`, which must succeed: its standard output, then its standard
/// error (where the cache's counts are).
fn ckc(dir: &Path, args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_ckc")).args(args).env("CHECKERS_CACHE_STATS", "1").current_dir(dir).output().expect("run ckc");
    assert!(out.status.success(), "ckc {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("checkers-cache-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    std::fs::copy(root.join("examples/sort.ck"), dir.join("sort.ck")).unwrap();
    dir
}

fn cache_line(out: &str) -> Option<String> {
    out.lines().find(|l| l.starts_with("cache: ") && !l.contains("modules")).map(str::to_string)
}

/// Forget the verified modules (#628), so the next check asks Z3 again.
fn forget_modules(dir: &Path) {
    let _ = std::fs::remove_dir_all(dir.join(".checkers/modules"));
}

/// Answers reused, out of answers asked for.
fn counts(out: &str) -> (usize, usize) {
    match cache_line(out) {
        None => (0, 0),
        Some(line) => {
            let nums: Vec<usize> = line.split_whitespace().filter_map(|w| w.parse().ok()).collect();
            assert_eq!(nums.len(), 2, "{line}");
            (nums[0], nums[1])
        }
    }
}

/// The output without its cache lines (the diagnostics and the count of
/// obligations proved): the same, cached or not.
fn proofs(out: &str) -> String {
    out.lines().filter(|l| !l.starts_with("cache: ")).map(|l| format!("{l}\n")).collect()
}

#[test]
fn second_check_reuses_answers() {
    let dir = scratch("reuse");
    let first = ckc(&dir, &["check", "sort.ck"]);
    // Only a query asked twice in one run (the same text, so the same answer)
    // can be reused, and only if the first answer is stored before the second
    // is asked: when both run at once, nothing is.
    let (reused, asked) = counts(&first);
    assert!(asked > 0 && reused * 2 < asked, "nothing cached yet:\n{first}");
    forget_modules(&dir);
    let second = ckc(&dir, &["check", "sort.ck"]);
    let (reused, asked) = counts(&second);
    assert!(asked > 0, "a cache line:\n{second}");
    assert_eq!(reused, asked, "every answer reused:\n{second}");
    assert_eq!(proofs(&first), proofs(&second));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn mismatched_entry_is_ignored() {
    let dir = scratch("mismatch");
    let first = ckc(&dir, &["check", "sort.ck"]);
    forget_modules(&dir);
    // Change one byte of each stored query: as a hash collision would look.
    for e in std::fs::read_dir(dir.join(".checkers/z3")).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            continue;
        }
        let text = std::fs::read_to_string(&p).unwrap();
        let (header, rest) = text.split_once('\n').unwrap();
        let changed = rest.replacen("(set-logic ALL)", "(set-logic ALl)", 1);
        std::fs::write(&p, format!("{header}\n{changed}")).unwrap();
    }
    let again = ckc(&dir, &["check", "sort.ck"]);
    // No stored entry matches: as in a first run, at most a query asked twice
    // in this run is reused.
    let (reused, asked) = counts(&again);
    assert!(asked > 0 && reused * 2 < asked, "no entry matches:\n{again}");
    assert_eq!(proofs(&first), proofs(&again));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn no_cache_flag() {
    let dir = scratch("off");
    ckc(&dir, &["check", "--no-cache", "sort.ck"]);
    assert!(!dir.join(".checkers").exists());
    let _ = std::fs::remove_dir_all(&dir);
}

/// The number of modules remembered (#628), out of the program's modules.
fn modules(out: &str) -> Option<(usize, usize)> {
    let line = out.lines().find(|l| l.contains("modules verified before"))?;
    let nums: Vec<usize> = line.split_whitespace().filter_map(|w| w.parse().ok()).collect();
    Some((nums[0], nums[1]))
}

fn ckc_status(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_ckc")).args(args).current_dir(dir).output().expect("run ckc");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out.status.success(), text)
}

/// `CHECKERS_STD_CACHE`: the standard library's modules are remembered,
/// and Z3's answers to their queries kept, in that directory, even with
/// `--no-cache`; the program's own modules are proved from scratch.
#[test]
fn std_cache_keeps_only_the_standard_library() {
    let dir = scratch("std");
    let std_cache = dir.join("std-cache");
    let check = || {
        let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
            .args(["check", "--no-cache", "sort.ck"])
            .env("CHECKERS_CACHE_STATS", "1")
            .env("CHECKERS_STD_CACHE", &std_cache)
            .current_dir(&dir)
            .output()
            .expect("run ckc");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
    };
    let first = check();
    assert!(modules(&first).is_some_and(|(k, _)| k == 0), "nothing remembered yet:\n{first}");
    assert!(std_cache.join("modules").is_dir() && std_cache.join("z3").is_dir(), "the standard library's proofs kept:\n{first}");
    let second = check();
    // Every module but the program's own (`sort`) verified before.
    let (k, n) = modules(&second).unwrap_or_else(|| panic!("a modules line:\n{second}"));
    assert!(n > 1 && k == n - 1, "the standard library's modules remembered:\n{second}");
    // The program's own queries asked again: at most those asked twice in
    // this run reused.
    let (reused, asked) = counts(&second);
    assert!(asked > 0 && reused * 2 < asked, "the program proved from scratch:\n{second}");
    assert_eq!(proofs(&first), proofs(&second));
    assert!(!dir.join(".checkers").exists(), "nothing cached beside the program");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn verified_modules_are_remembered() {
    let dir = scratch("modules");
    let first = ckc(&dir, &["check", "sort.ck"]);
    assert!(modules(&first).is_some_and(|(k, _)| k == 0), "nothing remembered yet:\n{first}");
    let second = ckc(&dir, &["check", "sort.ck"]);
    let (k, n) = modules(&second).unwrap_or_else(|| panic!("a modules line:\n{second}"));
    assert!(n > 0 && k == n, "every module remembered:\n{second}");
    assert_eq!(proofs(&first), proofs(&second));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn edited_module_is_checked_again() {
    let dir = scratch("edited");
    ckc(&dir, &["check", "sort.ck"]);
    let text = std::fs::read_to_string(dir.join("sort.ck")).unwrap();
    let wrong = text.replace("ensures sort [3, 1, 2] == [1, 2, 3]", "ensures sort [3, 1, 2] == [3, 2, 1]");
    assert_ne!(text, wrong);
    std::fs::write(dir.join("sort.ck"), wrong).unwrap();
    let (ok, out) = ckc_status(&dir, &["check", "sort.ck"]);
    assert!(!ok, "the false lemma fails:\n{out}");
    // A false lemma remembers nothing: it fails again.
    let (ok, again) = ckc_status(&dir, &["check", "sort.ck"]);
    assert!(!ok, "still fails:\n{again}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn editing_an_import_forgets_its_importer() {
    let dir = scratch("import");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    std::fs::copy(root.join("examples/resort.ck"), dir.join("resort.ck")).unwrap();
    ckc(&dir, &["check", "resort.ck"]);
    let all = ckc(&dir, &["check", "resort.ck"]);
    let (k, n) = modules(&all).unwrap();
    assert_eq!(k, n, "{all}");
    // A comment changes `sort`'s text, so `sort` and `resort` are verified again.
    let text = std::fs::read_to_string(dir.join("sort.ck")).unwrap();
    std::fs::write(dir.join("sort.ck"), format!("{text}\n# edited\n")).unwrap();
    let after = ckc(&dir, &["check", "resort.ck"]);
    let (k2, n2) = modules(&after).unwrap();
    assert_eq!((k2, n2), (n - 2, n), "{after}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn remembered_module_keeps_its_warnings() {
    let dir = scratch("warnings");
    std::fs::write(
        dir.join("never.ck"),
        "module never\n\nfn sign n -> r : n~Nat, r~Int\n    if n < 0 then -1 else 1\n\nlemma sign_two\n    ensures sign 2 == 1\n",
    )
    .unwrap();
    let (_, first) = ckc_status(&dir, &["check", "never.ck"]);
    assert!(first.contains("W022"), "a branch that never runs:\n{first}");
    let (_, second) = ckc_status(&dir, &["check", "never.ck"]);
    assert!(second.contains("W022"), "still reported when the module is remembered (#628):\n{second}");
    let third = ckc(&dir, &["check", "never.ck"]);
    assert!(modules(&third).is_some_and(|(k, n)| k == n), "{third}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module can use an instance declared in a module it doesn't import
/// (instances are found wherever their module is loaded, §9.8): editing that
/// instance forgets the module that used it.
#[test]
fn editing_an_unimported_instance_forgets_its_user() {
    let dir = scratch("instance");
    std::fs::create_dir_all(dir.join("k")).unwrap();
    std::fs::write(dir.join("k/cls.ck"), "module k.cls\n\nexport class Make t\n    fn make u -> r : u~Int, r~t\n").unwrap();
    let inst = |post: &str, body: &str| {
        format!("module k.inst\n\nimport k.cls (Make)\n\ninstance Make Int\n    fn make u -> r : u~Int, r~Int, r == {post}\n        {body}\n")
    };
    std::fs::write(dir.join("k/inst.ck"), inst("u + 1", "u + 1")).unwrap();
    // Doesn't import `k.inst`.
    std::fs::write(dir.join("k/user.ck"), "module k.user\n\nimport k.cls (Make)\n\nexport fn six -> r : r~Int, r == 6\n    Make.make 5\n").unwrap();
    std::fs::write(dir.join("main.ck"), "module main\n\nimport k.inst\nimport k.user (six)\n\nlemma six_is_six\n    ensures six == six\n").unwrap();
    let (ok, first) = ckc_status(&dir, &["check", "main.ck"]);
    assert!(ok, "{first}");
    std::fs::write(dir.join("k/inst.ck"), inst("u", "u")).unwrap();
    let (ok, again) = ckc_status(&dir, &["check", "main.ck"]);
    assert!(!ok && again.contains("E0450"), "`six` is proved again, and fails:\n{again}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// The same through an operator: `<=` on a type with an `Ord` instance in a
/// module not imported.
#[test]
fn editing_an_unimported_operator_instance_forgets_its_user() {
    let dir = scratch("operator");
    std::fs::create_dir_all(dir.join("k")).unwrap();
    std::fs::write(dir.join("k/box.ck"), "module k.box\n\nexport record Box\n    n~Int\n").unwrap();
    let inst = |op: &str| {
        format!("module k.inst\n\nimport k.box (Box)\n\ninstance Ord Box\n    fn le x y -> r : x~Box, y~Box, r~Bool, r == (x.n {op} y.n)\n        x.n {op} y.n\n")
    };
    std::fs::write(dir.join("k/inst.ck"), inst("<=")).unwrap();
    // Doesn't import `k.inst`.
    std::fs::write(dir.join("k/user.ck"), "module k.user\n\nimport k.box (Box)\n\nexport fn ordered -> r : r~Bool, r\n    Box 1 <= Box 2\n").unwrap();
    std::fs::write(dir.join("main.ck"), "module main\n\nimport k.inst\nimport k.user (ordered)\n\nlemma ordered_is_ordered\n    ensures ordered == ordered\n").unwrap();
    let (ok, first) = ckc_status(&dir, &["check", "main.ck"]);
    assert!(ok, "{first}");
    std::fs::write(dir.join("k/inst.ck"), inst(">=")).unwrap();
    let (ok, again) = ckc_status(&dir, &["check", "main.ck"]);
    assert!(!ok && again.contains("E0450"), "`ordered` is proved again, and fails:\n{again}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module's own function proved while the module is checked, so that its
/// value is known there (§8.9), isn't proved again by the proofs phase: Z3
/// is asked about its obligation once. The check succeeds only if `SIZE`'s
/// value is known.
#[test]
fn proved_on_demand_once() {
    let dir = scratch("early");
    std::fs::write(
        dir.join("early.ck"),
        "module early\n\nimport std.collection.array\n\nfn size k -> r : k~Nat, r~Int\n    let n = count (array.repeat k 7) 7\n    if n >= 1 then count (array.repeat (n - 1) 7) 7 - 3 else 0\n\nlet SIZE = size 9\n\nfn by_constant k -> r : k~Int, r~Nat\n    if k < 0 then SIZE else 0\n",
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc")).args(["check", "--no-cache", "early.ck"]).env("CHECKERS_SMT_DUMP", "1").current_dir(&dir).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    let dump = String::from_utf8_lossy(&out.stderr);
    // `(n - 1)`, at bytes 151 to 158.
    assert_eq!(dump.lines().filter(|l| l.starts_with(";; ── NatSub at Span { start: 151,")).count(), 1, "asked once:\n{dump}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Calls and field reads carry their source positions, which never reach a
/// query: moving every position (a comment before the module) asks Z3
/// nothing new.
#[test]
fn moved_positions_reuse_answers() {
    let dir = scratch("moved");
    let first = ckc(&dir, &["check", "sort.ck"]);
    let text = std::fs::read_to_string(dir.join("sort.ck")).unwrap();
    std::fs::write(dir.join("sort.ck"), format!("# Every position moves.\n\n{text}")).unwrap();
    let second = ckc(&dir, &["check", "sort.ck"]);
    assert!(modules(&second).is_some_and(|(k, n)| k < n), "the edited module is verified again:\n{second}");
    let (reused, asked) = counts(&second);
    assert!(asked > 0, "a cache line:\n{second}");
    assert_eq!(reused, asked, "every answer reused:\n{second}");
    assert_eq!(proofs(&first), proofs(&second));
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module's key only finds where it was remembered: the texts the key
/// stands for (its own, the standard library's, each module it depends
/// on, and the key's) are kept beside the remembered modules, and a check
/// compares them with its own. A kept text that differs (as one that
/// collided with the check's, kept first, would) makes the check verify
/// the module again rather than take another key's result.
#[test]
fn a_module_key_is_confirmed_by_its_text() {
    let dir = scratch("confirmed");
    let first = ckc(&dir, &["check", "sort.ck"]);
    let again = ckc(&dir, &["check", "sort.ck"]);
    let (k, n) = modules(&again).unwrap_or_else(|| panic!("a modules line:\n{again}"));
    assert!(n > 0 && k == n, "every module remembered:\n{again}");

    let texts = dir.join(".checkers/modules/texts");
    let kept: Vec<PathBuf> = std::fs::read_dir(&texts).map(|d| d.map(|e| e.unwrap().path()).collect()).unwrap_or_default();
    assert!(!kept.is_empty(), "the texts of the keys are kept in {}", texts.display());
    for p in &kept {
        let mut text = std::fs::read(p).unwrap();
        text.push(b'\n');
        std::fs::write(p, text).unwrap();
    }
    let after = ckc(&dir, &["check", "sort.ck"]);
    let (k, n) = modules(&after).unwrap_or_else(|| panic!("a modules line:\n{after}"));
    assert_eq!((k, n), (0, n), "no kept text matches: every module verified again:\n{after}");
    assert_eq!(proofs(&first), proofs(&after));
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module's key covers everything its proofs and `check`s depend on, at
/// any depth, even when keys are first asked for while the program is
/// still being loaded: here `mid` runs `twice` while it is checked, which
/// proves `base` (§8.9) and asks for keys before `top`'s import of `mid`,
/// and `mid`'s of `base`'s module, are all recorded. Editing `base` makes
/// `top`'s closed lemma, which runs `twice` through `four`, run again.
#[test]
fn editing_a_module_two_imports_down_forgets_its_importers() {
    let dir = scratch("depth");
    let base = |body: &str| format!("module base\n\nexport fn twice n -> r : n~Int, r~Int\n    {body}\n");
    std::fs::write(dir.join("base.ck"), base("n + n")).unwrap();
    std::fs::write(
        dir.join("mid.ck"),
        "module mid\n\nimport base (twice)\n\nlet N = twice 3\n\nexport fn pick k -> r : k~Int, r~Nat\n    if k < 0 then N else 0\n\nexport fn four -> r : r~Int\n    twice 2\n",
    )
    .unwrap();
    std::fs::write(dir.join("top.ck"), "module top\n\nimport mid (four)\n\nlemma four_is_four\n    ensures four == 4\n").unwrap();
    let (ok, first) = ckc_status(&dir, &["check", "top.ck"]);
    assert!(ok, "{first}");
    std::fs::write(dir.join("base.ck"), base("n + n + 1")).unwrap();
    let (ok, again) = ckc_status(&dir, &["check", "top.ck"]);
    assert!(!ok && again.contains("E0260"), "`top`'s lemma runs again, and fails:\n{again}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module proved while the program is still being loaded, for a value
/// known at compile time (§8.9), is found under the key it was remembered
/// with: its key stands for the whole standard library's text, not only
/// the part loaded so far. Here `mid`'s bound `N` runs `base`'s `less`
/// before `top` imports `std.hint`; a second check asks Z3 nothing.
#[test]
fn a_module_proved_while_loading_is_found_remembered() {
    let dir = scratch("loading");
    std::fs::write(dir.join("base.ck"), "module base\n\nexport fn less a b -> r : a~Nat, b~Nat, b <= a, r~Nat\n    a - b\n").unwrap();
    std::fs::write(dir.join("mid.ck"), "module mid\n\nimport base (less)\n\nlet N = less 9 4 - 2\n\nexport fn pick k -> r : k~Int, r~Nat\n    if k < 0 then N else 0\n").unwrap();
    std::fs::write(dir.join("top.ck"), "module top\n\nimport mid (pick)\nimport std.hint\n\nexport fn two -> r : r~Nat\n    pick (hint.blackbox 2)\n").unwrap();
    let first = ckc(&dir, &["check", "top.ck"]);
    assert!(modules(&first).is_some_and(|(k, _)| k == 0), "nothing remembered yet:\n{first}");
    let second = ckc(&dir, &["check", "top.ck"]);
    let (k, n) = modules(&second).unwrap_or_else(|| panic!("a modules line:\n{second}"));
    assert!(n > 0 && k == n, "every module remembered:\n{second}");
    assert_eq!(counts(&second), (0, 0), "Z3 asked nothing:\n{second}");
    assert_eq!(proofs(&first), proofs(&second));
    let _ = std::fs::remove_dir_all(&dir);
}
