//! Z3's answers are kept while they can be asked for again: a module's,
//! until its proofs phase ends, and none once its check is over. They were
//! kept for the whole process (#1469): a process checking program after
//! program in itself, as the golden tests do, held every answer it had been
//! given (about 1 GB in the golden tests), and `ckc check` held every
//! module's answers to the end (171 MB at `smt/main.ck`'s peak heap).
//!
//! The heap is counted here, by this test's own allocator: what a check
//! leaves in use after it returns, which is exact and the same in every run.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicIsize, Ordering::Relaxed};

#[global_allocator]
static GLOBAL: Counted = Counted;

/// The system's allocator, counting the bytes in use.
struct Counted;

static IN_USE: AtomicIsize = AtomicIsize::new(0);

// SAFETY: each call is the system allocator's; the count doesn't touch the memory.
unsafe impl GlobalAlloc for Counted {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        IN_USE.fetch_add(layout.size() as isize, Relaxed);
        unsafe { System.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        IN_USE.fetch_add(layout.size() as isize, Relaxed);
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        IN_USE.fetch_sub(layout.size() as isize, Relaxed);
        unsafe { System.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        IN_USE.fetch_add(new_size as isize - layout.size() as isize, Relaxed);
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

/// Program `n`: an enum of 10 constructors, a function over it, and `fns`
/// functions with postconditions about it, each proved by Z3. No two
/// programs' queries share the lines defining the enum and the function.
fn program(n: usize, fns: usize) -> (String, String) {
    let name = format!("held{n}");
    let mut s = format!("module {name}\n\nexport enum Shape\n");
    for c in 0..10 {
        s += &format!("    S{c} a b : a~Nat, b~Nat\n");
    }
    s += "\nexport fn weight x -> r : x~Shape, r~Nat\n    match x\n";
    for c in 0..10 {
        s += &format!("        S{c} a b -> a + b + {c}\n");
    }
    for i in 0..fns {
        s += &format!("\nexport fn f{i} x -> r : x~Shape, r~Nat, weight x <= r\n    weight x + {i}\n");
    }
    (format!("{name}.ck"), s)
}

/// Checking program after program in one process, as the golden tests do:
/// what each check leaves in use for its proofs, the bytes it leaves with
/// 100 obligations proved less those it leaves with none (the rest is the
/// program's, not its proofs'). Each obligation proved left 557 bytes when
/// every answer was kept for the process; now 72, what the process
/// remembers of its module (that it was verified). At most 200.
#[test]
fn a_check_leaves_no_answers_behind() {
    let dir = std::env::temp_dir().join(format!("checkers-answers-held-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    checkers::verify::set_cache(None);
    checkers::verify::set_std_cache(Some(dir.join("std")));
    let check = |n: usize, fns: usize| {
        let dir = dir.clone();
        checkers::with_big_stack(move || {
            let (file, text) = program(n, fns);
            std::fs::write(dir.join(&file), &text).unwrap();
            let c = checkers::check_in(&file, &text, &dir);
            assert_eq!(c.errors(), 0, "{file} has errors");
            assert_eq!(c.proved, c.obligations, "{file}: not every obligation proved");
            assert!(c.proved >= fns, "{file}: only {} obligations proved", c.proved);
        });
        IN_USE.load(Relaxed)
    };
    // The first also proves the standard library's modules, once.
    check(0, 100);
    let (programs, fns) = (4, 100);
    // What `programs` checks leave in use, each of a program of its own.
    let mut n = 0;
    let mut left = |fns: usize| {
        let before = IN_USE.load(Relaxed);
        let after = (0..programs).map(|_| {
            n += 1;
            check(n, fns)
        });
        after.last().unwrap() - before
    };
    let without = left(0);
    let with = left(fns);
    let _ = std::fs::remove_dir_all(&dir);
    let per = (with - without) as f64 / (programs * fns) as f64;
    assert!(per <= 200.0, "each obligation proved left {per:.0} bytes in use after its check ({programs} checks of {fns}: {with} bytes; of none: {without})");
}
