//! The standard library is read from disk (#603): `CHECKERS_STD` picks the
//! directory, an edit to it takes effect without rebuilding `ckc`, and a
//! broken or missing standard library is reported, not hidden.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn ckc(std_dir: &Path, cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(args)
        .current_dir(cwd)
        .env("CHECKERS_STD", std_dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc")
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

/// A copy of the standard library, and a directory for a program.
fn scratch(name: &str) -> (PathBuf, PathBuf) {
    let dir = std::env::temp_dir().join(format!("checkers-std-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let (std_dir, prog) = (dir.join("std"), dir.join("prog"));
    std::fs::create_dir_all(&std_dir).unwrap();
    std::fs::create_dir_all(&prog).unwrap();
    copy_std(&Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib"), &std_dir);
    (std_dir, prog)
}

/// The standard library's files under `src`, its subdirectories too
/// (`collection/`), copied to `to`.
fn copy_std(src: &Path, to: &Path) {
    for e in std::fs::read_dir(src).unwrap() {
        let e = e.unwrap();
        let path = e.path();
        if path.is_file() {
            std::fs::copy(&path, to.join(e.file_name())).unwrap();
        } else if path.is_dir() && !e.file_name().to_string_lossy().starts_with('.') {
            // Not `.checkers/`, the cache a check of a file here leaves (#591).
            std::fs::create_dir_all(to.join(e.file_name())).unwrap();
            copy_std(&path, &to.join(e.file_name()));
        }
    }
}

fn append(path: &Path, more: &str) {
    let mut s = std::fs::read_to_string(path).unwrap();
    s += more;
    std::fs::write(path, s).unwrap();
}

#[test]
fn edits_take_effect_without_rebuilding() {
    let (std_dir, prog) = scratch("edit");
    append(&std_dir.join("collection").join("list.ck"), "\nexport fn second xs -> n : xs~List Nat, n~Nat\n    match xs\n        _ :: y :: _ -> y\n        _           -> 0\n");
    std::fs::write(prog.join("p.ck"), "module p\n\nimport std.collection.list\n\nlemma second_of_three\n    ensures list.second [1, 2, 3] == 2\n").unwrap();
    let out = ckc(&std_dir, &prog, &["check", "p.ck"]);
    assert!(out.status.success(), "{}", text(&out.stderr));
    assert_eq!(text(&out.stderr), "p.ck: 0 errors, 0 warnings\n");
}

#[test]
fn missing_standard_library() {
    let (_, prog) = scratch("missing");
    let nowhere = prog.join("nowhere");
    std::fs::write(prog.join("p.ck"), "module p\n").unwrap();
    let out = ckc(&nowhere, &prog, &["check", "p.ck"]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(
        text(&out.stderr),
        format!(
            "error: the standard library was not found; looked in:\n  {}\nhelp: set CHECKERS_STD to the directory holding prelude.ck\n",
            nowhere.display()
        )
    );
}

#[test]
fn misnamed_standard_library_module() {
    let (std_dir, prog) = scratch("misnamed");
    let bag = std_dir.join("collection").join("bag.ck");
    let s = std::fs::read_to_string(&bag).unwrap().replace("module std.collection.bag", "module bag");
    std::fs::write(&bag, s).unwrap();
    std::fs::write(prog.join("p.ck"), "module p\n\nimport std.collection.bag\n").unwrap();
    let out = ckc(&std_dir, &prog, &["check", "p.ck"]);
    assert_eq!(out.status.code(), Some(1));
    let err = text(&out.stderr);
    assert!(err.contains("error[E0223]: this file must declare `module std.collection.bag`, because it is imported as `std.collection.bag`"), "{err}");
    assert!(err.contains(" --> <std>/collection/bag.ck:"), "{err}");
}

#[test]
fn builtin_without_implementation() {
    let (std_dir, prog) = scratch("builtin");
    append(&std_dir.join("collection").join("bag.ck"), "\nexport fn twice b -> c : b~Bag, c~Bag\n    __builtin\n");
    std::fs::write(prog.join("p.ck"), "module p\n\nimport std.collection.bag\n").unwrap();
    let out = ckc(&std_dir, &prog, &["check", "p.ck"]);
    assert_eq!(out.status.code(), Some(1));
    let err = text(&out.stderr);
    assert!(err.contains("error[E0361]: the runtime has no builtin `std.collection.bag.twice`"), "{err}");
    assert!(err.contains("help: add it to `rt/src/builtins/bag.rs`, or give `twice` a body in Checkers"), "{err}");
}

/// Every builtin the runtime implements is listed in SPEC §16.3, in its
/// module's row (M13).
#[test]
fn every_builtin_is_in_the_spec() {
    let spec = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("SPEC.md")).unwrap();
    let start = spec.find("### 16.3").expect("§16.3");
    let table = &spec[start..start + spec[start..].find("\n### ").unwrap()];
    let mut missing = Vec::new();
    for (name, _, _) in checkers_rt::builtins::all() {
        let (module, f) = name.rsplit_once('.').unwrap();
        let row = table.lines().find(|l| l.starts_with('|') && l.split('|').nth(1).is_some_and(|c| c.contains(&format!("`{module}`"))));
        if !row.is_some_and(|r| r.split('|').nth(3).is_some_and(|c| c.contains(&format!("`{f}`")))) {
            missing.push(*name);
        }
    }
    assert!(missing.is_empty(), "builtins missing from SPEC §16.3: {missing:?}");
}

/// The types the runtime implements that aren't resources. Each may be
/// copied and dropped: data, authorities (SPEC §8.2), handles that are shared
/// (§8.5, `Stopper`, `Killer`), and `Future`, a resource when it gives one.
const ORDINARY_BUILTIN_TYPES: [&str; 20] = [
    "std.core.Type",
    "std.core.Int",
    "std.core.Size",
    "std.decimal.Decimal",
    "std.files.IoError",
    "std.io.World",
    "std.io.Io",
    "std.cown.Cown",
    "std.future.Future",
    "std.net.Stopper",
    "std.proc.Killer",
    "std.cown.Sched",
    "std.files.Fs",
    "std.system.Env",
    "std.system.Proc",
    "std.system.Net",
    "std.system.Clock",
    "std.terminal.Term",
    "std.collection.array.Array",
    "std.collection.bag.Bag",
];

/// Every type the runtime implements says that it is a resource
/// (`__resource`), or is listed above: one that is a resource and doesn't
/// say so could be copied and dropped (#1656).
#[test]
fn every_builtin_type_is_a_resource_or_listed() {
    fn files(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
        for e in std::fs::read_dir(dir).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                files(&p, out);
            } else if p.extension().is_some_and(|x| x == "ck") {
                out.push(p);
            }
        }
    }
    let mut all = Vec::new();
    files(&Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib"), &mut all);
    let (mut plain, mut resources) = (Vec::new(), Vec::new());
    for f in all {
        let s = std::fs::read_to_string(&f).unwrap();
        let module = s.lines().find_map(|l| l.strip_prefix("module ")).unwrap_or("std.prelude").trim().to_string();
        let lines: Vec<&str> = s.lines().collect();
        for (k, l) in lines.iter().enumerate() {
            let Some((_, rest)) = l.split_once("abstract enum ").filter(|(before, _)| ["export ", "internal "].contains(before)) else { continue };
            let name = format!("{module}.{}", rest.split_whitespace().next().unwrap());
            match lines.get(k + 1).filter(|l| l.starts_with(' ')).map(|l| l.trim()) {
                None => plain.push(name),
                Some("__resource") => resources.push(name),
                Some(_) => {}
            }
        }
    }
    plain.sort();
    resources.sort();
    let mut listed = ORDINARY_BUILTIN_TYPES.to_vec();
    listed.sort();
    assert_eq!(plain, listed, "a type the runtime implements is `__resource`, or listed in ORDINARY_BUILTIN_TYPES");
    assert_eq!(resources, ["std.files.File", "std.net.Conn", "std.net.Listener", "std.proc.Child"]);
}

/// A standard-library file checked by itself is warned about as any other
/// file is, a `match` on `Seq.uncons` (W011) too; loaded by a program, not.
/// `None` and `Some`, not imported here, are found by the type matched.
#[test]
fn a_standard_library_file_is_warned_about() {
    let (std_dir, prog) = scratch("uncons");
    let file = std_dir.join("probe.ck");
    std::fs::write(
        &file,
        "module std.probe\n\nimport std.seq (Seq)\nimport std.core (Nat)\nimport std.collection.list (List)\n\nexport fn size xs -> n : xs~List Nat, n~Nat\n    match Seq.uncons xs\n        None           -> 0\n        Some (_, rest) -> 1 + size rest\n",
    )
    .unwrap();
    let out = ckc(&std_dir, &prog, &["check", file.to_str().unwrap()]);
    let err = text(&out.stderr);
    assert!(err.starts_with("warning[W011]: match on `xs` itself, not on `Seq.uncons xs`\n"), "{err}");
    assert!(err.ends_with("probe.ck: 0 errors, 1 warning\n"), "{err}");
    std::fs::write(prog.join("p.ck"), "module p\n\nimport std.probe\n\nexport fn f n -> r : n~Nat, r~Nat\n    probe.size [n]\n").unwrap();
    let out = ckc(&std_dir, &prog, &["check", "p.ck"]);
    assert_eq!(text(&out.stderr), "p.ck: 0 errors, 0 warnings\n");
}

/// A standard-library file checked by itself (as an editor does) is checked
/// as the standard library: `__builtin` is allowed (#629).
#[test]
fn checking_a_standard_library_file() {
    let (std_dir, prog) = scratch("itself");
    for m in ["decimal.ck", "core.ck", "prelude.ck", "json.ck"] {
        let out = ckc(&std_dir, &prog, &["check", std_dir.join(m).to_str().unwrap()]);
        let err = text(&out.stderr);
        assert!(out.status.success(), "{m}:\n{err}");
        assert!(err.ends_with(&format!("{m}: 0 errors, 0 warnings\n")), "{m}:\n{err}");
    }
    // A file elsewhere that says it is a standard-library module is not.
    std::fs::write(prog.join("fake.ck"), "module std.fake\n\nexport fn f n -> m : n~Int, m~Int\n    __builtin\n").unwrap();
    let out = ckc(&std_dir, &prog, &["check", "fake.ck"]);
    let err = text(&out.stderr);
    assert!(err.contains("error[E0223]: `std.fake` is a name of the standard library's"), "{err}");
    assert!(err.contains("= help: give the module another name, such as `fake`"), "{err}");
    assert!(err.contains("E0356"), "{err}");
    // Nor is another copy's, but that copy can be used.
    let copy = prog.join("copy");
    std::fs::create_dir_all(&copy).unwrap();
    copy_std(&std_dir, &copy);
    let out = ckc(&std_dir, &prog, &["check", "copy/hash.ck"]);
    let err = text(&out.stderr);
    assert!(err.contains("error[E0223]: `std.hash` is a name of the standard library's"), "{err}");
    assert!(err.contains("= help: to check another copy of the standard library, set `CHECKERS_STD` to its directory"), "{err}");
    assert!(err.ends_with("copy/hash.ck: 1 error, 0 warnings\n"), "{err}");
    let out = ckc(&copy, &prog, &["check", "copy/hash.ck"]);
    assert!(out.status.success(), "{}", text(&out.stderr));
}

/// A file with the name of a standard-library module gives one result,
/// whichever way its classes are hashed, and so does one whose own name
/// has that form.
#[test]
fn a_file_named_as_a_standard_library_module() {
    let (std_dir, prog) = scratch("named");
    let body = "import std.core (Functor, Result, Ok)\n\nexport class Applicative f : Functor f\n    fn pure x -> r : x~a, r~f a\n\ninstance Applicative (Result e)\n    fn pure x\n        Ok x\n";
    std::fs::write(prog.join("p.ck"), format!("module std.monad\n\n{body}")).unwrap();
    std::fs::write(prog.join("std.monad.ck"), body).unwrap();
    // With the cache, so only the first run proves the standard library.
    let check = |file: &str| Command::new(env!("CARGO_BIN_EXE_ckc")).args(["check", file]).current_dir(&prog).env("CHECKERS_STD", &std_dir).output().expect("run ckc");
    let results = |file: &str| -> std::collections::BTreeSet<String> { (0..6).map(|_| text(&check(file).stderr)).collect() };
    let named = results("p.ck");
    assert_eq!(named.len(), 1, "{named:#?}");
    let err = named.first().unwrap();
    assert!(err.contains("E0223") && err.ends_with("p.ck: 1 error, 0 warnings\n"), "{err}");
    let headerless = results("std.monad.ck");
    assert_eq!(headerless.len(), 1, "{headerless:#?}");
    let err = headerless.first().unwrap();
    assert!(err.contains("E0101") && err.ends_with("std.monad.ck: 1 error, 0 warnings\n"), "{err}");
}

/// Its proofs and closed lemmas run once (#629).
#[test]
fn a_standard_library_file_reports_once() {
    let (std_dir, prog) = scratch("once");
    append(&std_dir.join("collection").join("list.ck"), "\nlemma sort_keeps\n    ensures sort [2, 1] == [2, 1]\n\nfn bigger n -> m : n~Nat, m~Nat, m > n\n    n\n");
    let out = ckc(&std_dir, &prog, &["check", std_dir.join("collection").join("list.ck").to_str().unwrap()]);
    let err = text(&out.stderr);
    assert_eq!(err.matches("error[E0260]").count(), 1, "{err}");
    assert_eq!(err.matches("error[E0450]").count(), 1, "{err}");
}

/// A literal's type is in scope only where its module is imported, directly
/// or through other imports (SPEC §6 rule 13): `std.char`, which `std.string`
/// imports, can't have a string literal. It is a type error at the literal,
/// so the lemma holding it is not run.
#[test]
fn a_literal_whose_module_imports_this_one() {
    let (std_dir, prog) = scratch("literal-cycle");
    let char_ck = std_dir.join("char.ck");
    append(&char_ck, "\nlemma strings_differ\n    ensures \"a\" == \"b\"\n");
    let line = std::fs::read_to_string(&char_ck).unwrap().lines().count();
    std::fs::write(prog.join("p.ck"), "module p\n").unwrap();
    let out = ckc(&std_dir, &prog, &["check", "p.ck"]);
    assert_eq!(out.status.code(), Some(1));
    let gutter = " ".repeat(line.to_string().len());
    let at = |col: usize, under: &str| {
        format!(
            "error[E0208]: `String`, the type of a string literal, is declared in module `std.string`, which this module doesn't import\n{gutter}--> <std>/char.ck:{line}:{col}\n{gutter} |\n{line} |     ensures \"a\" == \"b\"\n{gutter} | {under} a `String`\n{gutter} = note: module `std.string` imports this module, so this module can't import it\n"
        )
    };
    assert_eq!(text(&out.stderr), format!("{}\n{}\np.ck: 2 errors, 0 warnings\n", at(13, "            ^^^"), at(20, "                   ^^^")));
}

/// Where the module can import it, the `help:` says how.
#[test]
fn a_literal_whose_module_is_not_imported() {
    let (std_dir, prog) = scratch("literal-import");
    std::fs::write(std_dir.join("lit.ck"), "module std.lit\n\nlemma lists_differ\n    ensures [1] == [2]\n").unwrap();
    let out = ckc(&std_dir, &prog, &["check", std_dir.join("lit.ck").to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let err = text(&out.stderr);
    let at = |col: usize, under: &str| {
        format!(
            "error[E0208]: `std.collection.list.List`, the type of a list literal, is declared in module `std.collection.list`, which this module doesn't import\n --> {}:4:{col}\n  |\n4 |     ensures [1] == [2]\n  | {under} a `std.collection.list.List`\n  = help: add `import std.collection.list (List)`\n",
            std_dir.join("lit.ck").display()
        )
    };
    assert_eq!(err, format!("{}\n{}\n{}: 2 errors, 0 warnings\n", at(13, "            ^^^"), at(20, "                   ^^^"), std_dir.join("lit.ck").display()));
}

/// A total function may not call a `partial` function of the standard
/// library, as it may not call one of its own module (E0302). `down` is
/// imported only through its module, so the message names it `list.down`
/// (SPEC §6 rule 8).
#[test]
fn a_standard_library_partial_function() {
    let (std_dir, prog) = scratch("partial");
    append(&std_dir.join("collection").join("list.ck"), "\nexport partial fn down n -> r : n~Nat, r~Nat\n    if n == 0 then 0 else down (n - 1)\n");
    std::fs::write(prog.join("p.ck"), "module p\n\nimport std.collection.list\n\nfn total n -> r : n~Nat, r~Nat\n    list.down n\n").unwrap();
    let out = ckc(&std_dir, &prog, &["check", "p.ck"]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(
        text(&out.stderr),
        "error[E0302]: `list.down` is `partial`, so `total` cannot call it\n --> p.ck:6:5\n  |\n6 |     list.down n\n  |     ^^^^^^^^^\n  = help: mark `total` as `partial fn` too\n\np.ck: 1 error, 0 warnings\n"
    );
}

/// Every builtin with an effect returns an action, `Io t`, and every
/// builtin that returns one has an effect (SPEC §8.1): the standard
/// library's signatures agree with the runtime's list of them, so no
/// builtin with an effect can be called, and none can run, while a program
/// is compiled.
#[test]
fn every_builtin_with_an_effect_returns_an_action() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib");
    let mut wrong = Vec::new();
    let mut seen = Vec::new();
    for entry in std::fs::read_dir(&dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|e| e != "ck") {
            continue;
        }
        let text = std::fs::read_to_string(&path).unwrap();
        let module = format!("std.{}", path.file_stem().unwrap().to_string_lossy());
        let lines: Vec<&str> = text.lines().collect();
        for (k, line) in lines.iter().enumerate() {
            // A top-level function: its signature, to the line before its body.
            let Some(rest) = line.strip_prefix("export fn ").or_else(|| line.strip_prefix("fn ")) else { continue };
            let name = rest.split_whitespace().next().unwrap();
            let mut sig = line.to_string();
            let mut j = k + 1;
            while j < lines.len() && lines[j].starts_with("        ") && !lines[j].trim_start().starts_with('#') {
                sig.push_str(lines[j]);
                j += 1;
            }
            if lines.get(j).is_none_or(|l| l.trim() != "__builtin") {
                continue;
            }
            // The result's typing: `r~Io …` for the result named after `->`.
            let result = sig.split("->").nth(1).and_then(|r| r.split_whitespace().next());
            let action = result.is_some_and(|r| sig.contains(&format!("{r}~Io ")) || sig.contains(&format!("{r}~Io(")));
            let full = format!("{module}.{name}");
            let effect = checkers_rt::builtins::EFFECTS.contains(&full.as_str());
            if action != effect {
                wrong.push(format!("{full}: {}", if effect { "has an effect but returns no `Io`" } else { "returns `Io` but isn't in the runtime's EFFECTS" }));
            }
            seen.push(full);
        }
    }
    for e in checkers_rt::builtins::EFFECTS {
        if !seen.iter().any(|s| s == e) {
            wrong.push(format!("{e}: in EFFECTS, but no such builtin in the standard library"));
        }
    }
    assert!(wrong.is_empty(), "builtins and actions disagree: {wrong:#?}");
}

/// No builtin without an effect reaches the world outside the program
/// (SPEC §8.1): the code a builtin outside the runtime's list of effects
/// runs, followed through the functions of the builtins' modules it calls,
/// uses none of the runtime's ways out to the operating system, the clock
/// or the scheduler. So evaluating a call of one, in pure code or while a
/// program is compiled, touches nothing outside it.
#[test]
fn only_builtins_with_effects_reach_the_world() {
    const WAYS_OUT: &[&str] = &[
        "std::env",
        "std::fs",
        "std::net",
        "std::process",
        "std::thread",
        "std::time",
        "libc::",
        "crate::behav",
        "crate::confine",
        "crate::fiber",
        "crate::io",
        "crate::poll",
        "blocking(",
        "Place::",
    ];
    // Each top-level item of the builtins' modules, by what it defines: a
    // builtin's symbol (`builtin!(ckb_files_read, …`) or a function's name.
    // Comments are left out: they may name a way out they don't take.
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("rt/src/builtins");
    let mut items: Vec<(String, String)> = Vec::new();
    for entry in std::fs::read_dir(&dir).unwrap() {
        let text = std::fs::read_to_string(entry.unwrap().path()).unwrap();
        let mut current = false;
        for line in text.lines() {
            let code = line.split("//").next().unwrap();
            let defined = code.strip_prefix("builtin!(").map(|r| r.split(',').next().unwrap().trim().to_string()).or_else(|| {
                let r = code.trim_start_matches("pub(crate) ").trim_start_matches("pub ").trim_start_matches("unsafe ");
                r.strip_prefix("fn ").map(|r| r.split(['(', '<']).next().unwrap().to_string())
            });
            if let Some(name) = defined {
                items.push((name, code.to_string()));
                current = true;
            } else if !code.starts_with([' ', '}', ')']) && !code.is_empty() {
                // Another item (`const`, `use`, `impl`, `mod`): not a body.
                current = false;
            } else if current {
                let body = &mut items.last_mut().unwrap().1;
                body.push('\n');
                body.push_str(code);
            }
        }
    }
    // Whether `text` calls the function `name`: `name(` not preceded by a
    // name's character or a `.` (a method of the same name).
    let calls = |text: &str, name: &str| {
        let pat = format!("{name}(");
        text.match_indices(&pat).any(|(i, _)| !text[..i].ends_with(|c: char| c.is_alphanumeric() || c == '_' || c == '.'))
    };
    let mut wrong = Vec::new();
    for (name, sym, _) in checkers_rt::builtins::all() {
        if checkers_rt::builtins::EFFECTS.contains(name) {
            continue;
        }
        // The items it reaches, each with the item it was reached from.
        let mut reached: Vec<(String, usize)> = vec![(sym.to_string(), usize::MAX)];
        let mut k = 0;
        while k < reached.len() {
            let here = reached[k].0.clone();
            for (_, text) in items.iter().filter(|(n, _)| *n == here) {
                if let Some(way) = WAYS_OUT.iter().find(|w| text.contains(*w)) {
                    let mut path = vec![here.clone()];
                    let mut j = reached[k].1;
                    while j != usize::MAX {
                        path.push(reached[j].0.clone());
                        j = reached[j].1;
                    }
                    path.reverse();
                    wrong.push(format!("{name}: `{way}` in {}", path.join(" → ")));
                }
                for (callee, _) in &items {
                    if !reached.iter().any(|(r, _)| r == callee) && calls(text, callee) {
                        reached.push((callee.clone(), k));
                    }
                }
            }
            k += 1;
        }
    }
    wrong.sort();
    wrong.dedup();
    assert!(wrong.is_empty(), "builtins without effects that reach the world: {wrong:#?}");
}

/// A standard-library module of only `internal` declarations gives a
/// program nothing (SPEC §6 rule 11): importing it is E0297, with a note
/// that it is internal to `std`; E0220's list and import completion leave it
/// out; `std`'s own modules import it.
#[test]
fn an_internal_module_is_not_listed_outside_std() {
    let (std_dir, prog) = scratch("internal-module");
    std::fs::write(std_dir.join("hidden.ck"), "module std.hidden\n\nimport std.core (Nat)\n\ninternal fn shared -> n : n~Nat\n    1\n").unwrap();
    std::fs::write(
        std_dir.join("shows.ck"),
        "module std.shows\n\nimport std.core (Nat)\nimport std.hidden\n\nexport fn one -> n : n~Nat\n    hidden.shared\n",
    )
    .unwrap();
    std::fs::write(prog.join("p.ck"), "module p\n\nimport std.hidden\nimport std.shows\nimport std.nothing\n\nlemma shows_one\n    ensures shows.one == 1\n").unwrap();
    let out = ckc(&std_dir, &prog, &["check", "p.ck"]);
    let err = text(&out.stderr);
    assert!(
        err.contains(
            "error[E0297]: module `std.hidden` exports nothing\n --> p.ck:3:8\n  |\n3 | import std.hidden\n  |        ^^^^^^^^^^ nothing here this module can use\n  = note: `std.hidden` is internal to `std`\n"
        ),
        "{err}"
    );
    assert!(err.contains("error[E0220]: unknown module `std.nothing`"), "{err}");
    assert!(err.contains("std.seq, std.shows,"), "{err}");
    assert!(!err.contains("std.hidden,"), "{err}");
    assert!(err.contains("p.ck: 2 errors, 0 warnings"), "{err}");

    std::fs::write(prog.join("q.ck"), "module q\n\nimport std.\n").unwrap();
    let out = ckc(&std_dir, &prog, &["complete", "q.ck", "2", "11"]);
    let offered = text(&out.stdout);
    assert!(offered.contains("\"shows\""), "{offered}");
    assert!(!offered.contains("\"hidden\""), "{offered}");
    // Within `std` it is offered.
    std::fs::write(std_dir.join("more.ck"), "module std.more\n\nimport std.\n").unwrap();
    let out = ckc(&std_dir, &std_dir, &["complete", "more.ck", "2", "11"]);
    assert!(text(&out.stdout).contains("\"hidden\""), "{}", text(&out.stdout));
}
