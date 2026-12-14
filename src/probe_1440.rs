//! TEMPORARY probe for #1440, run by PR CI's unit tests on macOS; removed
//! before the pull request is ready.

use std::path::Path;

fn write_program(dir: &Path, test: &str) {
    std::fs::create_dir_all(dir.join("a")).unwrap();
    std::fs::write(
        dir.join("main.ck"),
        format!(
            "module main

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import a.b (greeting)

fn stray n -> r : n~Int, r~Int
    n

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System {{ term }} = sys
        terminal.print_line greeting term
        pure ({test})
"
        ),
    )
    .unwrap();
    std::fs::write(dir.join("a/b.ck"), "module a.b\n\nexport fn greeting -> s : s~String\n    \"one\"\n").unwrap();
}

fn ready(dir: &Path) -> crate::Ready {
    let main = dir.join("main.ck");
    let text = std::fs::read_to_string(&main).unwrap();
    match crate::prepare(main.to_str().unwrap(), &text, dir, false) {
        Ok(r) => r,
        Err(ran) => panic!("{}", ran.report),
    }
}

fn differ(a: &[u8], b: &[u8]) -> String {
    let n = a.iter().zip(b).filter(|(x, y)| x != y).count();
    let first = a.iter().zip(b).position(|(x, y)| x != y);
    format!("sizes {} {}, {n} bytes differ, first at {first:?}", a.len(), b.len())
}

#[test]
fn probe_1440_warm_build_is_cold_build() {
    crate::with_big_stack(probe);
}

fn probe() {
    let dir = std::env::temp_dir().join(format!("probe-1440-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    write_program(&dir, "if args == [] then Success else Failure 3");
    let main = dir.join("main.ck");
    let cache = crate::build_cache::Cache::new(dir.join(".checkers"), main.to_str().unwrap(), false).unwrap();
    ready(&dir).write(&dir.join("first"), Some(cache.code())).ok().unwrap();
    write_program(&dir, "if args != [] then Failure 4 else Success");
    let r = ready(&dir);
    let isa = crate::native::host_isa().unwrap();
    let warm_o = crate::native::object(&r.e.g, r.main, isa.clone(), Some(cache.code())).ok().unwrap();
    let cold_o = crate::native::object(&r.e.g, r.main, isa, None).ok().unwrap();
    eprintln!("PROBE objects: equal {} ({})", warm_o == cold_o, differ(&warm_o, &cold_o));
    let mut r = r;
    r.write(&dir.join("warm"), Some(cache.code())).ok().unwrap();
    r.write(&dir.join("cold"), None).ok().unwrap();
    r.write(&dir.join("cold2"), None).ok().unwrap();
    let rd = |n: &str| std::fs::read(dir.join(n)).unwrap();
    eprintln!("PROBE programs warm/cold: equal {} ({})", rd("warm") == rd("cold"), differ(&rd("warm"), &rd("cold")));
    eprintln!("PROBE programs cold/cold2: equal {} ({})", rd("cold") == rd("cold2"), differ(&rd("cold"), &rd("cold2")));
    // The cause: a C program linked under two names.
    std::fs::write(dir.join("t.c"), "int main(void) { return 0; }\n").unwrap();
    for (sub, name) in [("x", "one"), ("y", "one"), ("z", "two")] {
        std::fs::create_dir_all(dir.join(sub)).unwrap();
        let st = std::process::Command::new("cc").arg("-o").arg(dir.join(sub).join(name)).arg(dir.join("t.c")).status().unwrap();
        assert!(st.success());
    }
    let x = std::fs::read(dir.join("x/one")).unwrap();
    let y = std::fs::read(dir.join("y/one")).unwrap();
    let z = std::fs::read(dir.join("z/two")).unwrap();
    eprintln!("PROBE cc same name, other dir: equal {}", x == y);
    eprintln!("PROBE cc other name: equal {} ({})", x == z, differ(&x, &z));
    assert!(rd("warm") == rd("cold") && rd("cold") == rd("cold2"), "PROBE: the programs differ");
    assert!(x == y, "PROBE: cc's output depends on its directory");
    if cfg!(target_vendor = "apple") {
        assert!(x != z, "PROBE: cc's output doesn't depend on its name");
    } else {
        assert!(x == z, "PROBE: cc's output depends on its name");
    }
}
