//! Checking takes time in proportion to the program: a chain of n operators
//! (`1 + 1 + … + 1`) is a tree n deep, and work done again at each level for
//! everything below it makes the time grow with n². And a literal in the
//! program doesn't make checking slower than the work its types need.

use std::path::Path;
use std::process::Command;

/// The types and lemmas phases' time, in milliseconds, for a closed lemma
/// `ensures <expr> == n`.
fn check_time(dir: &Path, name: &str, term: &str, op: &str, n: usize, wrap: fn(String) -> String) -> f64 {
    let chain = vec![term; n].join(&format!(" {op} "));
    source_time(dir, name, &format!("module {name}\n\nlemma chain_sums\n    ensures {} == {n}\n", wrap(chain)))
}

/// The types and lemmas phases' time, in milliseconds, for module `name`.
fn source_time(dir: &Path, name: &str, source: &str) -> f64 {
    let file = dir.join(format!("{name}.ck"));
    std::fs::write(&file, source).unwrap();
    // The fastest of a few runs: the least disturbed by other tests.
    (0..3)
        .map(|_| {
            let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
                .args(["check", "--no-cache", &format!("{name}.ck")])
                .current_dir(dir)
                .env("CHECKERS_PHASE_TIME", "1")
                .output()
                .expect("run ckc");
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(out.status.success(), "{name}: {err}{}", String::from_utf8_lossy(&out.stdout));
            let prefix = format!("{name}.ck: ");
            let times: Vec<f64> = err
                .lines()
                .filter_map(|l| l.strip_prefix(&prefix))
                .filter(|l| l.starts_with("types ") || l.starts_with("lemmas "))
                .map(|l| l.split(' ').nth(1).unwrap().parse::<f64>().unwrap())
                .collect();
            assert_eq!(times.len(), 2, "{name}: no phase times in\n{err}");
            times.iter().sum::<f64>()
        })
        .fold(f64::INFINITY, f64::min)
}

/// Four times the operators may take at most ten times as long: quadratic
/// work takes sixteen times. (Linear work takes four to six: code
/// generation's share grows a little faster than the program.)
fn assert_linear(name: &str, term: &str, op: &str, wrap: fn(String) -> String) {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let small = check_time(&dir, &format!("{name}1000"), term, op, 1000, wrap);
    let large = check_time(&dir, &format!("{name}4000"), term, op, 4000, wrap);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(large < 10.0 * small.max(20.0), "{name}: 1000 operators took {small:.0} ms, 4000 took {large:.0} ms");
}

#[test]
fn a_chain_of_additions_checks_in_linear_time() {
    assert_linear("add", "1", "+", |c| c);
}

#[test]
fn a_chain_of_concatenations_checks_in_linear_time() {
    assert_linear("concat", "\"a\"", "++", |c| format!("len ({c})"));
}

/// A recursive function building a list of `n` in an accumulator: running
/// it takes n steps, each with the list so far.
const BUILD: &str = "export fn build n acc -> r : n~Nat, acc~List Nat, r~List Nat
    decreasing n
    if n == 0 then acc else build (n - 1) (0 :: acc)

";

/// Checking `source(name, n)` for a `large` literal may take at most `factor`
/// times as long as for a `small` one (time below 20 ms doesn't count).
fn assert_literal_costs(name: &str, small: usize, large: usize, factor: f64, source: fn(&str, usize) -> String) {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let time = |n: usize| source_time(&dir, &format!("{name}{n}"), &source(&format!("{name}{n}"), n));
    let (t_small, t_large) = (time(small), time(large));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        t_large < factor * t_small.max(20.0),
        "{name}: {small} took {t_small:.0} ms, {large} took {t_large:.0} ms"
    );
}

/// A type that needs a call's value: checking runs the call, each step
/// taking the same time however long the list built so far. Four times the
/// steps may take at most eight times as long: quadratic work takes sixteen.
#[test]
fn running_a_call_while_checking_takes_linear_time() {
    assert_literal_costs("by_type", 2000, 8000, 8.0, |name, n| {
        format!(
            "module {name}\n\n{BUILD}export fn pick xs -> t : xs~List Nat, t~Type\n    match xs\n        []     -> Bool\n        _ :: _ -> Nat\n\n\
             export fn by_type -> v : v~pick (build {n} [])\n    0\n"
        )
    });
}

/// A literal at a type with an instance of `Build` (§9.8): four times the
/// elements may take at most eight times as long.
#[test]
fn a_literal_of_an_array_checks_in_linear_time() {
    assert_literal_costs("array_literal", 4000, 16000, 8.0, |name, n| {
        format!("module {name}\n\nexport fn array_literal x -> xs : x~Int, xs~Array Int\n    [{}]\n", vec!["x"; n].join(", "))
    });
}

/// The same where its type is found only after it.
#[test]
fn a_literal_decided_later_checks_in_linear_time() {
    assert_literal_costs("later_literal", 4000, 16000, 8.0, |name, n| {
        format!(
            "module {name}\n\nexport fn later_literal x -> xs : x~Int, xs~Array Int\n    let ys = [{}]\n    ys\n",
            vec!["x"; n].join(", ")
        )
    });
}

/// A field of a call's result, where no type needs the call's value:
/// checking doesn't run it, so the literal doesn't change the time. (Running
/// it would stop at the unfolding limit, still many times as long.)
#[test]
fn reading_a_field_of_a_call_does_not_run_it() {
    assert_literal_costs("by_field", 2000, 2_000_000, 3.0, |name, n| {
        format!(
            "module {name}\n\nrecord Box\n    value~Nat\n\n{BUILD}fn wrap xs -> r : xs~List Nat, r~Box\n    match xs\n        []     -> Box 0\n        _ :: _ -> Box 1\n\n\
             export fn by_field -> v : v~Nat\n    (wrap (build {n} [])).value\n"
        )
    });
}

/// The peak heap, in bytes, of `ckc check` on a function adding its
/// argument to itself n times, `x + x + … + x`, and a `check` calling it. `x`
/// is an `Int` of any size, so each `+` tests for small integers: about a
/// block per operator.
#[cfg(target_os = "linux")]
fn check_peak_heap(dir: &Path, name: &str, n: usize) -> u64 {
    let chain = vec!["x"; n].join(" + ");
    source_usage(dir, name, &format!("module {name}\n\nfn f x -> r : x~Int, r~Int\n    {chain}\n\nlemma chain_sums\n    ensures f 1 == {n}\n")).1
}

/// The types and lemmas phases' time, in milliseconds, and the peak heap,
/// in bytes, of `ckc check` on module `name`.
///
/// The phases' time is the module's own: not the standard library's
/// checking and proofs, about 0.8 s of CPU time on Z3's threads, which
/// varies by 0.15 s from run to run and would hide what the module adds.
///
/// The peak heap is the most memory `ckc` held allocated at once
/// (`CHECKERS_PEAK_HEAP=1`): exact, and the same in every run. The peak
/// resident memory isn't: it holds about 90 MB that don't grow with the
/// program (the compiler's code, Z3's memory), and the allocator takes
/// memory from the system in steps of 5 MB to 80 MB, so what a doubling
/// of 2,000 `let`s added to it ranged from half to twice what the program
/// held (2,000 to 4,000 lets of closures added 8 MB to 11 MB, 4,000 to
/// 8,000 added 32 MB to 33 MB; the heap's peak grew by 16 MB and 33 MB).
///
/// A run that takes longer than `DEADLINE` fails: work that grows faster
/// than the program is reported, not waited for.
#[cfg(target_os = "linux")]
fn source_usage(dir: &Path, name: &str, source: &str) -> (f64, u64) {
    source_usage_with(dir, name, source, &[])
}

/// `source_usage`, with environment variables `envs` set for `ckc`.
#[cfg(target_os = "linux")]
fn source_usage_with(dir: &Path, name: &str, source: &str, envs: &[(&str, &Path)]) -> (f64, u64) {
    let file = dir.join(format!("{name}.ck"));
    std::fs::write(&file, source).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_ckc"));
    cmd
        .args(["check", "--no-cache", &format!("{name}.ck")])
        .current_dir(dir)
        .env("CHECKERS_PHASE_TIME", "1")
        .env("CHECKERS_PEAK_HEAP", "1")
        .envs(envs.iter().copied());
    let out = output_within_deadline(&mut cmd, name);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{name}: ckc failed:\n{err}{}", String::from_utf8_lossy(&out.stdout));
    let prefix = format!("{name}.ck: ");
    let times: Vec<f64> = err
        .lines()
        .filter_map(|l| l.strip_prefix(&prefix))
        .filter(|l| l.starts_with("types ") || l.starts_with("lemmas "))
        .map(|l| l.split(' ').nth(1).unwrap().parse::<f64>().unwrap())
        .collect();
    assert_eq!(times.len(), 2, "{name}: no phase times in\n{err}");
    let heap = err
        .lines()
        .find_map(|l| l.strip_prefix("peak heap: ")?.strip_suffix(" bytes")?.parse().ok())
        .unwrap_or_else(|| panic!("{name}: no peak heap in\n{err}"));
    (times.iter().sum(), heap)
}

/// Runs `cmd` to its end and gives what it printed, or panics once it has
/// run longer than `DEADLINE`. Its output is read while it runs: a program
/// printing more than a pipe holds (64 KiB on Linux) waits for it to be
/// read, and would never end.
#[cfg(target_os = "linux")]
fn output_within_deadline(cmd: &mut Command, name: &str) -> std::process::Output {
    use std::io::Read;
    let mut child = cmd.stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn().expect("run ckc");
    let drain = |mut r: Box<dyn Read + Send>| {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            r.read_to_end(&mut buf).expect("read ckc's output");
            buf
        })
    };
    let stdout = drain(Box::new(child.stdout.take().unwrap()));
    let stderr = drain(Box::new(child.stderr.take().unwrap()));
    let started = std::time::Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait for ckc") {
            break status;
        }
        if started.elapsed() > DEADLINE {
            let _ = child.kill();
            let _ = child.wait();
            panic!("{name}: ckc took more than {} s", DEADLINE.as_secs());
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    };
    std::process::Output { status, stdout: stdout.join().unwrap(), stderr: stderr.join().unwrap() }
}

/// The longest `source_usage` waits for one run of `ckc`: the largest
/// programs measured take a few seconds.
#[cfg(target_os = "linux")]
const DEADLINE: std::time::Duration = std::time::Duration::from_secs(120);

/// Code generation keeps memory in proportion to the function: Cranelift's
/// SSA builder, given a variable per `let`, keeps a map per variable as long
/// as the function's block count, n² for n additions. 4,000, 8,000 and
/// 16,000 operators peak at a heap of 179 MB, 356 MB and 711 MB. (Their
/// peak resident memory was 242–256 MB, 412–416 MB and 732–737 MB, and with
/// a variable per `let` 372–376 MB, 1,160–1,164 MB and 4,243–4,247 MB.) A
/// fixed part cancels out of the increments: linear memory adds twice as
/// much for the second 8,000 operators as for the 4,000 before them, n² four
/// times. The second may add at most three times the first (2.00; 3.96 with
/// a block-count map per variable).
#[cfg(target_os = "linux")]
#[test]
fn additions_compile_in_linear_memory() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-memory", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let [small, medium, large] = [4000, 8000, 16000].map(|n| check_peak_heap(&dir, &format!("mem{n}"), n));
    let _ = std::fs::remove_dir_all(&dir);
    let (first, second) = (medium.saturating_sub(small), large.saturating_sub(medium));
    let mb = |b: u64| b / (1 << 20);
    assert!(
        second < 3 * first,
        "4000 operators took a heap of {} MB at peak, 8000 took {} MB, 16000 took {} MB: the second 8000 added {:.2} times what the 4000 before them did",
        mb(small),
        mb(medium),
        mb(large),
        second as f64 / first as f64
    );
}

/// The least phases' time of a few runs of `ckc check`, and its peak heap, on a
/// function of 4,000, 8,000 and 16,000 `let`s, `let a{i} = {step(a{i-1})}`,
/// over values of type `ty`, with no `check`: only elaboration is measured.
/// The least of a few runs is the least disturbed by other tests.
#[cfg(target_os = "linux")]
fn lets_usage(tag: &str, ty: &str, step: fn(&str) -> String) -> [(f64, u64); 3] {
    lets_usage_by(tag, ty, &|i| format!("    let a{i} = {}
", step(&format!("a{}", i - 1))))
}

/// `lets_usage`, with `line(i)` the lines defining `a{i}` from `a{i-1}`.
#[cfg(target_os = "linux")]
fn lets_usage_by(tag: &str, ty: &str, line: &dyn Fn(usize) -> String) -> [(f64, u64); 3] {
    lets_usage_in(tag, "", &format!("x -> r : x~{ty}, r~{ty}"), line)
}

/// `lets_usage_by`, with `f`'s parameters and signature `sig` (`x` among
/// them), after the lines `imports`.
#[cfg(target_os = "linux")]
fn lets_usage_in(tag: &str, imports: &str, sig: &str, line: &dyn Fn(usize) -> String) -> [(f64, u64); 3] {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-{tag}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let usage = |n: usize| {
        let name = format!("{tag}{n}");
        let mut s = format!("module {name}\n\n{imports}export fn f {sig}\n    let a0 = x\n");
        for i in 1..=n {
            s += &line(i);
        }
        s += &format!("    a{n}\n");
        (0..7).map(|_| source_usage(&dir, &name, &s)).fold((f64::INFINITY, u64::MAX), |(t, m), (t2, m2)| (t.min(t2), m.min(m2)))
    };
    let at = LETS.map(usage);
    let _ = std::fs::remove_dir_all(&dir);
    at
}

/// The sizes `lets_usage` measures. The peak heap is the larger of the
/// standard library's checking and the function's: below about 4,000 `let`s,
/// the standard library's can be the larger, and what a doubling adds to the
/// peak isn't what the function's memory grew by.
#[cfg(target_os = "linux")]
const LETS: [usize; 3] = [4000, 8000, 16000];

/// Linear memory and time for `lets_usage`'s measurements.
///
/// Memory: what each doubling adds to the peak heap, twice as much the
/// second time for linear memory, four times for quadratic; the fixed part
/// (the standard library) cancels out. The second may add up to three times
/// the first.
///
/// Time: the module's own phases (`source_usage`), about 40 ms with one
/// `let`. Four times the lets may take at most eight times as long: linear
/// work takes four times (2.5 to 3.7 measured, as time per instruction
/// grows with the memory a run touches), quadratic sixteen.
#[cfg(target_os = "linux")]
fn assert_lets_linear(tag: &str, [a, b, c]: [(f64, u64); 3]) {
    let mb = |bytes: u64| bytes as f64 / (1 << 20) as f64;
    let (first, second) = (mb(b.1) - mb(a.1), mb(c.1) - mb(b.1));
    let [n0, n1, n2] = LETS;
    assert!(
        second <= 3.0 * first,
        "{tag}: peak heap: {n0} to {n1} lets added {first:.1} MB, {n1} to {n2} added {second:.1} MB"
    );
    assert!(c.0 <= 8.0 * a.0, "{tag}: types and lemmas: {n0} lets took {:.0} ms, {n2} took {:.0} ms", a.0, c.0);
}

/// A function of n `let`s, each joining a string to the one before. `a{i}`'s
/// value, `x ++ "a" ++ … ++ "a"`, is i deep, and each `let` after it refers
/// to it. Shared, the values take memory in proportion to n; copied for each
/// local that holds one, they took n²/2 (2,000 took 350 MB and 2.8 s to
/// elaborate, 8,000 took 4.6 GB and 44 s). So did the names of every local in
/// scope, kept for each operator's message. (Now 4,000 to 8,000 lets add
/// 11 MB to the peak heap, 8,000 to 16,000 21 MB, and 16,000 take 2.5 times
/// the time of 4,000. Without sharing, 2,000 to 4,000 lets added 850 MB to
/// the peak resident memory, 4,000 to 8,000 3,396 MB, and 8,000 took 15
/// times the time of 2,000.)
#[cfg(target_os = "linux")]
#[test]
fn a_chain_of_lets_checks_in_linear_time_and_memory() {
    assert_lets_linear("by_let", lets_usage("by_let", "String", |a| format!("{a} ++ \"a\"")));
}

/// A function of n `let`s, each binding a closure over the one before, and
/// the next calling it. Each of these walked or copied every local before
/// it: a closure's environment, copied for each call of it and each local
/// after it; each call's question whether the closure captured an effect,
/// asked by writing out the values of the locals it refers to; the name
/// chosen for its type's parameter in the index's hover text, compared with
/// every local's; native code's compiler, rewriting all the code after each
/// closure's `let` (and keeping each copy until the end), then looking
/// through it for a use of the closure; and the inliner, putting each
/// erased `let` into all the code after it. 2,000 lets took 4.5 s and
/// 2.4 GB, 8,000 ran out of memory. (Now 4,000 to 8,000 lets add 32 MB to
/// the peak heap, 8,000 to 16,000 65 MB, and 16,000 take 3.7 times the time
/// of 4,000.)
#[cfg(target_os = "linux")]
#[test]
fn a_chain_of_lets_of_closures_checks_in_linear_time_and_memory() {
    assert_lets_linear("by_closure", lets_usage_by("by_closure", "Int", &|i| format!("    let g{i} = \\y -> y + a{}\n    let a{i} = g{i} 1\n", i - 1)));
}

/// `a_chain_of_lets_of_closures_checks_in_linear_time_and_memory`, in a
/// function given a capability. Each call of a closure asks whether it
/// captured one, and with one in scope, the answer was looked for in the
/// closure's value written out: `g{i}`'s refers to `a{i-1}`, whose value,
/// `x + 1 + … + 1`, is i deep. 8,000 lets took 9.3 times as long as 2,000
/// (7.35 s and 0.79 s, release). Which bound locals a local refers to is
/// decided once, from the term that defined it: 1.6 times as long (0.75 s
/// and 0.46 s), as without the capability. (16,000 take 3.7 times the time
/// of 4,000.)
#[cfg(target_os = "linux")]
#[test]
fn a_chain_of_lets_of_closures_given_an_effect_checks_in_linear_time_and_memory() {
    assert_lets_linear(
        "by_closure_fx",
        lets_usage_in("by_closure_fx", "import std.terminal (Term)\n\n", "x term -> r : x~Int, term~Term, r~Int", &|i| {
            format!("    let g{i} = \\y -> y + a{}\n    let a{i} = g{i} 1\n", i - 1)
        }),
    );
}

/// A function of n `let`s, each adding one to the one before. Each `+` asks
/// what its operands are known to be at compile time, which bounds its
/// range. Asked of a local by evaluating and quoting its value, `x + 1 + … +
/// 1`, each `+` walked every one before it: 8,000 lets took 16 times as
/// long as 2,000 (91 s and 5.6 s). What a local is known to be is decided
/// once, from the term that defined it: 1.4 to 1.8 times as long. (16,000
/// take 2.6 times the time of 4,000.)
#[cfg(target_os = "linux")]
#[test]
fn a_chain_of_additions_in_lets_checks_in_linear_time_and_memory() {
    assert_lets_linear("by_add", lets_usage("by_add", "Int", |a| format!("{a} + 1")));
}

/// A function of n `let`s, each calling a class's function on the one
/// before. Each call keeps its context for later: to find its instance's
/// dictionary, and to check the call once it is found. Copied, each kept
/// context held every local in scope, n²/2 for n calls: 2,000 took 1.3 GB
/// and 4,000 took 5.1 GB. Persistent, they take 141 MB and 157 MB, and
/// 8,000 191 MB. Each call also walked every local, to find the
/// dictionaries in scope and the locals an unknown depends on, and built
/// an environment of them all to evaluate its dictionary: 8,000 took 7.3
/// times as long as 2,000 with these, 2.8 times without. And each call
/// looked its function's name up among the locals, a walk over all of them
/// when the name isn't a local's: 16,000 took 14 times as long as 4,000
/// (5.0 s and 0.36 s to elaborate, release), and 32,000 took 33 s. Looked
/// up in a map of the locals' names, 3.5 times, and 32,000 take 1.7 s;
/// 4,000 to 8,000 lets add 55 MB to the peak heap, 8,000 to 16,000 110 MB.
#[cfg(target_os = "linux")]
#[test]
fn a_chain_of_class_calls_in_lets_checks_in_linear_time_and_memory() {
    assert_lets_linear("by_class", lets_usage("by_class", "Int", |a| format!("add {a} 1")));
}

/// A function of n `let`s, each using a global function, `not`, eight
/// times. A name is looked up among the locals first: compared with each
/// local in scope, each use took time in proportion to the locals before
/// it, and 8,000 lets took 6.7 times as long as 2,000 (6.6 s and 1.0 s).
/// Looked up in a map from each name to the levels of the locals of that
/// name, 1.8 times as long (16,000 take 3.0 times the time of 4,000).
/// Each `==` then copied the names of every local in scope, for a message
/// it might give: 16,000 lets took 13 times as long as 4,000 (8.3 s and
/// 0.63 s, release). Copied only for a message, 3.1 times (1.55 s and
/// 0.50 s to elaborate).
#[cfg(target_os = "linux")]
#[test]
fn a_chain_of_lets_using_a_global_name_checks_in_linear_time_and_memory() {
    let uses = format!("{}x == 0{}", "not (".repeat(8), ")".repeat(8));
    assert_lets_linear("by_global", lets_usage_by("by_global", "Int", &|i| format!("    let a{i} = if {uses} then a{} else a{}\n", i - 1, i - 1)));
}

/// A function of n `let`s, each calling a function of the same module on
/// the one before. Each such call may be recursion that a guessed measure
/// must make smaller, and kept where it was, with the facts there, for when
/// the module's end knows which calls are. Kept as an obligation, each held
/// a copy of every local in scope, n²/2 for n calls: 2,000 lets peaked at
/// 612 MB and 8,000 at 8.7 GB, and took 4.6 times the CPU time (5.6 s and
/// 1.2 s, release). Kept as the persistent context, and made an obligation
/// only for a call that is recursion, they peak at 147 MB and 183 MB, and
/// 8,000 take 1.15 times the time of 2,000.
#[cfg(target_os = "linux")]
#[test]
fn a_chain_of_calls_in_lets_checks_in_linear_time_and_memory() {
    let step = "fn step y -> r : y~Int, r~Int\n    y\n\n";
    assert_lets_linear("by_call", lets_usage_in("by_call", step, "x -> r : x~Int, r~Int", &|i| format!("    let a{i} = step a{}\n", i - 1)));
}

/// A module of n functions, each calling the one before twice: `d{i} k =
/// d{i-1} k + d{i-1} (k + k)`. Each `+` asks what its operands are known to
/// be at compile time, which bounds its range. Asked by evaluating
/// `d{i-1} k` with `k` a variable, it unfolded every function below it, once
/// for each path to it, 2^i calls: 12, 14 and 16 functions took 0.28 s, 2.3
/// s and 20.6 s to elaborate (release), and 250 more than `DEADLINE`. A
/// call on a value not known at compile time isn't known (§8.9), and isn't
/// unfolded: 16 functions take 0.7 ms.
///
/// The standard library's modules are proved once, and kept
/// (`CHECKERS_STD_CACHE`). Loading them peaks at a larger heap than 500
/// functions add to what they leave (the solutions of their unknowns that
/// nothing refers to are released once they are loaded), so the module is
/// measured from 1,000 functions. Each function is also elaborated in time
/// linear in the module's declarations (#926), which 4,000 functions
/// show. (1,000 to 2,000 functions add 15.1 MB to the peak heap, 2,000 to
/// 4,000 30.4 MB.)
#[cfg(target_os = "linux")]
#[test]
fn functions_each_calling_the_one_before_twice_check_in_linear_time_and_memory() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-twice", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let std_cache = dir.join("std");
    let sizes = [1000, 2000, 4000];
    let at = sizes.map(|n| {
        let name = format!("twice{n}");
        let mut s = format!("module {name}\n\nfn d0 k -> r : k~Int, r~Int\n    k\n");
        for i in 1..=n {
            s += &format!("\nexport fn d{i} k -> r : k~Int, r~Int\n    d{} k + d{} (k + k)\n", i - 1, i - 1);
        }
        (0..3).map(|_| source_usage_with(&dir, &name, &s, &[("CHECKERS_STD_CACHE", &std_cache)])).fold((f64::INFINITY, u64::MAX), |(t, m), (t2, m2)| (t.min(t2), m.min(m2)))
    });
    let _ = std::fs::remove_dir_all(&dir);
    let mb = |bytes: u64| bytes as f64 / (1 << 20) as f64;
    let [(t0, m0), (_, m1), (t2, m2)] = at;
    let (first, second) = (mb(m1) - mb(m0), mb(m2) - mb(m1));
    let [n0, n1, n2] = sizes;
    assert!(second <= 3.0 * first, "peak heap: {n0} to {n1} functions added {first:.1} MB, {n1} to {n2} added {second:.1} MB");
    assert!(t2 <= 8.0 * t0, "types and lemmas: {n0} functions took {t0:.0} ms, {n2} took {t2:.0} ms");
}

/// The peak heap of `ckc check` on a module of `n` functions, each with a
/// postcondition to prove about `weight`, a function over an enum of 300
/// constructors, and the mean size of the module's queries (from
/// `CHECKERS_SMT_TIME`): every query defines the enum and `weight`, so it is
/// large, and each function adds little else.
#[cfg(target_os = "linux")]
fn obligations_usage(dir: &Path, n: usize) -> (u64, f64) {
    let name = format!("obligations{n}");
    let mut s = format!("module {name}\n\nenum Shape\n");
    for c in 0..300 {
        s += &format!("    S{c} a b : a~Nat, b~Nat\n");
    }
    s += "\nfn weight x -> r : x~Shape, r~Nat\n    match x\n";
    for c in 0..300 {
        s += &format!("        S{c} a b -> a + b + {c}\n");
    }
    for i in 0..n {
        s += &format!("\nfn f{i} x -> r : x~Shape, r~Nat, weight x <= r\n    weight x + {i}\n");
    }
    proved_usage(dir, &name, &s, n)
}

/// The peak heap of `ckc check` on module `name`, of `source`, whose `n`
/// obligations must all be proved, and the mean size of the module's
/// queries (from `CHECKERS_SMT_TIME`).
#[cfg(target_os = "linux")]
fn proved_usage(dir: &Path, name: &str, s: &str, n: usize) -> (u64, f64) {
    std::fs::write(dir.join(format!("{name}.ck")), s).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["check", "--no-cache", &format!("{name}.ck")])
        .current_dir(dir)
        .env("CHECKERS_PEAK_HEAP", "1")
        .env("CHECKERS_SMT_TIME", "1")
        .output()
        .expect("run ckc");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{name}: ckc failed:\n{err}{}", String::from_utf8_lossy(&out.stdout));
    let said = format!("{}{err}", String::from_utf8_lossy(&out.stdout));
    assert!(said.contains(&format!("; {n} obligations proved")), "{name}: not every obligation proved:\n{said}");
    let heap = err
        .lines()
        .find_map(|l| l.strip_prefix("peak heap: ")?.strip_suffix(" bytes")?.parse().ok())
        .unwrap_or_else(|| panic!("{name}: no peak heap in\n{err}"));
    // `smt <ms> ms <bytes> bytes …`, for the module's own queries.
    let sizes: Vec<f64> = err
        .lines()
        .filter(|l| l.starts_with("smt ") && l.contains(&format!("#{name}.")))
        .filter_map(|l| l.split_whitespace().nth(3)?.parse().ok())
        .collect();
    assert!(!sizes.is_empty(), "{name}: no queries timed in\n{err}");
    (heap, sizes.iter().sum::<f64>() / sizes.len() as f64)
}

/// An obligation proved holds nothing of its query: the queries of a module
/// were each kept, in all their variants, until its last was answered, and
/// so were their texts (to find one asked twice), so the peak heap grew by
/// several queries' size for each obligation (5.2 times the mean query, 415
/// KB, from 250 to 1,000 obligations; 0.9 GB for `smt/term.ck`'s 1,057, 3.7
/// GB for a program of 6,224). Now each query's texts go when its answer is
/// final, and no more than a few wait for Z3: 0.16 times the mean query per
/// obligation, the obligations themselves. Each obligation added may add at
/// most half the mean query to the peak.
#[cfg(target_os = "linux")]
#[test]
fn a_proved_obligation_keeps_nothing_of_its_query() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-obligations", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (small, large) = (200, 800);
    let (heap_small, _) = obligations_usage(&dir, small);
    let (heap_large, query) = obligations_usage(&dir, large);
    let _ = std::fs::remove_dir_all(&dir);
    let per = heap_large.saturating_sub(heap_small) as f64 / (large - small) as f64;
    assert!(
        per < query / 2.0,
        "{small} obligations took a heap of {} KB at peak, {large} took {} KB: {per:.0} bytes per obligation added, {:.2} times the mean query ({query:.0} bytes)",
        heap_small / 1024,
        heap_large / 1024,
        per / query
    );
}

/// Obligations and branches asked about share the context they are in: each
/// copied every local in scope (its name, type, value and refined type, 272
/// bytes) and every fact, and kept the copies until the program was checked.
/// A module of 2,000 `let`s followed by n `if`s, each asking about both its
/// branches and a precondition inside, took 2.2 MB more at peak for each `if`
/// (869 MB for 400 of them, 247 MB for 100; 166 MB of the 455 MB `smt/main.ck`
/// held once its imports were loaded). Now each adds 5 KB, whatever the
/// locals in scope: each `if` may add less than 8 bytes per local in scope.
#[cfg(target_os = "linux")]
#[test]
fn obligations_share_the_locals_in_scope() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-in-scope", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let std_cache = dir.join("std");
    let locals = 2000;
    let sizes = [100, 400];
    let [small, large] = sizes.map(|n| {
        let name = format!("in_scope{n}");
        let mut s = format!("module {name}\n\nfn pos y -> r : y~Int, r~Int, y > 0\n    y\n\nexport fn f x -> r : x~Int, r~Int, x > 0\n");
        for i in 1..=locals {
            s += &format!("    let a{i} = {i}\n");
        }
        s += "    0";
        for j in 1..=n {
            s += &format!(" + (if x > {j} then pos x else 0)");
        }
        s += "\n";
        source_usage_with(&dir, &name, &s, &[("CHECKERS_STD_CACHE", &std_cache)]).1
    });
    let _ = std::fs::remove_dir_all(&dir);
    let per = large.saturating_sub(small) as f64 / (sizes[1] - sizes[0]) as f64;
    assert!(
        per < 8.0 * locals as f64,
        "{} `if`s after {locals} `let`s took a heap of {} MB at peak, {} took {} MB: {:.0} bytes per `if` added, {:.1} per local in scope",
        sizes[0],
        small >> 20,
        sizes[1],
        large >> 20,
        per,
        per / locals as f64
    );
}

/// The peak heap of `ckc check` on a module of `n` functions, each with a
/// postcondition about `lift`, which adds `weight`, a function over an enum
/// of 300 constructors of `fields` fields, to a call of `pos`, whose
/// postcondition is the fact needed; and the mean size of the module's
/// queries. Z3 gives up on each goal's first query, with the small work
/// limit (all of `weight` unfolded, and `pos`'s body), so each query waits
/// for the steps after, and the weaker ones prove it.
#[cfg(target_os = "linux")]
fn open_obligations_usage(dir: &Path, n: usize, fields: usize) -> (u64, f64) {
    let name = format!("open{n}_{fields}");
    let mut s = format!("module {name}\n\nenum Shape\n");
    let list = |f: &dyn Fn(usize) -> String, sep: &str| (0..fields).map(f).collect::<Vec<_>>().join(sep);
    let (vars, types) = (list(&|k| format!("a{k}"), " "), list(&|k| format!("a{k}~Nat"), ", "));
    for c in 0..300 {
        s += &format!("    S{c} {vars} : {types}\n");
    }
    s += "\nfn weight x -> r : x~Shape, r~Nat\n    match x\n";
    for c in 0..300 {
        s += &format!("        S{c} {} -> a0 + a1 + {c}\n", list(&|k| if k < 2 { format!("a{k}") } else { "_".into() }, " "));
    }
    s += "\nfn pos x -> r : x~Nat, r~Nat, 1 <= r\n    x * x + 1\n";
    s += "\nfn lift x -> r : x~Shape, r~Nat\n    weight x + pos (weight x)\n";
    for i in 0..n {
        s += &format!("\nfn f{i} x -> r : x~Shape, r~Nat, 1 <= r\n    lift x + {i}\n");
    }
    proved_usage(dir, &name, &s, n + 1)
}

/// A query Z3 doesn't settle with its first ask kept its texts in full,
/// every variant a later step may ask, until the module's queries were all
/// answered (859 MB of texts held at once in `smt/model.ck`, of 82 MB of
/// distinct lines): 50 to 200 such obligations added 6.9 times the mean
/// query each to the peak heap. Now a waiting query keeps its texts as runs
/// of numbers of lines in one table, as the queries waiting repeat most of
/// their lines: 0.60 times the mean query, and less since it keeps nothing
/// only a counterexample needs (below). Each obligation added may add at
/// most the mean query.
#[cfg(target_os = "linux")]
#[test]
fn an_open_obligation_keeps_its_query_as_lines() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-open", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (small, large) = (50, 200);
    let (heap_small, _) = open_obligations_usage(&dir, small, 2);
    let (heap_large, query) = open_obligations_usage(&dir, large, 2);
    let _ = std::fs::remove_dir_all(&dir);
    let per = heap_large.saturating_sub(heap_small) as f64 / (large - small) as f64;
    assert!(
        per < query,
        "{small} open obligations took a heap of {} KB at peak, {large} took {} KB: {per:.0} bytes per obligation added, {:.2} times the mean query ({query:.0} bytes)",
        heap_small / 1024,
        heap_large / 1024,
        per / query
    );
}

/// A waiting query kept a copy of every constructor's fields' sorts, which
/// only showing a counterexample needs: with constructors of 10 fields, 50
/// to 200 such obligations added 0.72 times the mean query each to the peak
/// heap (208 KB). Now the query is made again where there is a model to
/// show, and they add 0.06 times (16 KB). Each obligation added may add at
/// most 0.35 times. The peak moves by up to 5 MB with how many queries Z3
/// is working on at once, so there are enough obligations for the copies to
/// take four times that.
#[cfg(target_os = "linux")]
#[test]
fn an_open_obligation_keeps_no_constructors_fields() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-open-fields", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (small, large) = (25, 125);
    let (heap_small, _) = open_obligations_usage(&dir, small, 10);
    let (heap_large, query) = open_obligations_usage(&dir, large, 10);
    let _ = std::fs::remove_dir_all(&dir);
    let per = heap_large.saturating_sub(heap_small) as f64 / (large - small) as f64;
    assert!(
        per < 0.35 * query,
        "{small} open obligations took a heap of {} KB at peak, {large} took {} KB: {per:.0} bytes per obligation added, {:.2} times the mean query ({query:.0} bytes)",
        heap_small / 1024,
        heap_large / 1024,
        per / query
    );
}

/// The peak heap of `ckc check` on a module of `n` functions, each
/// recursing by a measure of `weight`, a function over an enum of 300
/// constructors, and each with a precondition, and the mean size of the
/// module's queries: whether each recursion ends without its precondition
/// is asked too (`ends_everywhere`).
#[cfg(target_os = "linux")]
fn measures_usage(dir: &Path, n: usize) -> (u64, f64) {
    let name = format!("measures{n}");
    let mut s = format!("module {name}\n\nenum Shape\n");
    for c in 0..300 {
        s += &format!("    S{c} a b : a~Nat, b~Nat\n");
    }
    s += "\nfn weight x -> r : x~Shape, r~Nat\n    match x\n";
    for c in 0..300 {
        s += &format!("        S{c} a b -> a + b + {c}\n");
    }
    for i in 0..n {
        s += &format!(
            "\nfn g{i} n x k -> r : n~Nat, x~Shape, k~Nat, 1 <= k, r~Nat\n    decreasing n + weight x + {i}\n    if n == 0 then {i} else g{i} (n - 1) x k\n"
        );
    }
    proved_usage(dir, &name, &s, 3 * n)
}

/// Whether each recursion ends without its function's preconditions was
/// asked of every such function's measures at once, each query made in
/// full first, every variant: 50 to 200 functions added 3.9 times the mean
/// query each to the peak heap (in `smt/main.ck`, 0.8 GB at once, before
/// `smt/printed.ck`'s proofs). Now each query is asked as it is made, and
/// keeps only the text asked next: 1.6 times the mean query, what the
/// proofs of the three obligations each function has hold. Each function
/// added may add at most 2.5 times the mean query.
#[cfg(target_os = "linux")]
#[test]
fn measures_asked_without_preconditions_keep_only_what_is_asked_next() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-measures", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (small, large) = (50, 200);
    let (heap_small, _) = measures_usage(&dir, small);
    let (heap_large, query) = measures_usage(&dir, large);
    let _ = std::fs::remove_dir_all(&dir);
    let per = heap_large.saturating_sub(heap_small) as f64 / (large - small) as f64;
    assert!(
        per < 2.5 * query,
        "{small} functions took a heap of {} KB at peak, {large} took {} KB: {per:.0} bytes per function added, {:.2} times the mean query ({query:.0} bytes)",
        heap_small / 1024,
        heap_large / 1024,
        per / query
    );
}

/// A module of n records, each with an instance of a class, a type
/// alias, a constant and a function using them, independent of each other.
/// Each group of the declaration order (a declaration's head, or its body)
/// walked every declaration of the module to find its own, every function
/// needed every instance's dictionary (an edge for each pair), the
/// positivity check asked of every type whether each other type's fields
/// mention it, and the instances' descriptors were looked at again after
/// each group: 2,000 of each took 18 times as long as 500 (13.4 s and
/// 0.74 s for the types phase, release). Now each group visits its own
/// declarations, and 2,000 take 2.8 times as long as 500 (0.48 s and
/// 0.17 s).
#[test]
fn independent_declarations_check_in_linear_time() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-decls", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let time = |n: usize| {
        let name = format!("decls{n}");
        let mut s = format!("module {name}\n\nexport class Size a\n    fn size x -> r : x~a, r~Int\n");
        for i in 0..n {
            s += &format!(
                "\nexport record R{i}\n    a{i}~Int\n\ninstance Size R{i}\n    fn size x\n        x.a{i}\n\n\
                 export type Small{i} = n~Int, 0 <= n, n <= {i}\n\nexport let C{i} = {i}\n\n\
                 export fn f{i} k -> r : k~R{i}, r~Int\n    size k + C{i}\n"
            );
        }
        source_time(&dir, &name, &s)
    };
    let (small, large) = (time(500), time(2000));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(large < 8.0 * small.max(20.0), "500 of each declaration took {small:.0} ms, 2000 took {large:.0} ms");
}

/// A function of n `let`s, each calling `step` on two fields of the one
/// before, and an obligation about the last: its largest query's size in
/// bytes (from `CHECKERS_SMT_TIME`) and the module's proofs phase's time in
/// milliseconds. A run that takes longer than `DEADLINE` fails.
#[cfg(target_os = "linux")]
fn let_chain_usage(dir: &Path, n: usize) -> (u64, f64) {
    let name = format!("let_chain{n}");
    let mut s = format!(
        "module {name}\n\nrecord R\n    items~List Nat\n    left~Nat\n\n\
         fn step xs budget -> r : xs~List Nat, budget~Nat, r~R, r.left <= budget\n    R xs budget\n\n\
         fn need left budget -> r : left~Nat, budget~Nat, left <= budget, r~Nat\n    left\n\n\
         export fn chain xs budget -> r : xs~List Nat, budget~Nat, r~Nat\n    let r0 = step xs budget\n"
    );
    for i in 1..n {
        s += &format!("    let r{i} = step (r{}.items ++ [{i}]) r{}.left\n", i - 1, i - 1);
    }
    s += &format!("    need r{}.left budget\n", n - 1);
    std::fs::write(dir.join(format!("{name}.ck")), s).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_ckc"));
    cmd
        .args(["check", "--no-cache", &format!("{name}.ck")])
        .current_dir(dir)
        .env("CHECKERS_PHASE_TIME", "1")
        .env("CHECKERS_SMT_TIME", "1");
    let out = output_within_deadline(&mut cmd, &name);
    let err = String::from_utf8_lossy(&out.stderr);
    let said = format!("{}{err}", String::from_utf8_lossy(&out.stdout));
    assert!(out.status.success(), "{name}: ckc failed:\n{said}");
    assert!(said.contains(&format!("{name}.ck: 0 errors, 0 warnings")), "{name}: not every obligation proved:\n{said}");
    // `smt <ms> ms <bytes> bytes …`, for the module's own queries.
    let largest = err
        .lines()
        .filter(|l| l.starts_with("smt ") && l.contains(&format!("#{name}.")))
        .filter_map(|l| l.split_whitespace().nth(3)?.parse().ok())
        .max()
        .unwrap_or_else(|| panic!("{name}: no queries timed in\n{err}"));
    let proofs = err
        .lines()
        .find_map(|l| l.strip_prefix(&format!("{name}.ck: proofs "))?.strip_suffix(" ms")?.parse().ok())
        .unwrap_or_else(|| panic!("{name}: no proofs phase time in\n{err}"));
    (largest, proofs)
}

/// An obligation after a chain of `let`s, each calling `step` on two fields
/// of the one before, had a query that doubled with each `let`: each was
/// put in for its local wherever it was used, the one before it twice
/// (4 lets: 24,449 bytes; 8: 496,829; 12: 8,299,212; 16: 133,108,441, and
/// 18 s to check; 32 ran out of memory). Now a `let`'s value is named once
/// in the query, and is that name wherever it is part of another: 16 lets
/// take a query of 30,068 bytes, 32 of 60,596, 64 of 121,652. Each doubling
/// may add at most three times what the one before added (two for linear
/// growth), and 64 lets may take at most four times the proofs phase of 16
/// (most of it the standard library's, the same at each size).
#[cfg(target_os = "linux")]
#[test]
fn a_chain_of_lets_proves_with_a_query_linear_in_its_length() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-let-chain", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let [(s16, t16), (s32, _), (s64, t64)] = [16, 32, 64].map(|n| let_chain_usage(&dir, n));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(s64 - s32 <= 3 * (s32 - s16), "largest query: 16 lets {s16} bytes, 32 lets {s32}, 64 lets {s64}");
    assert!(t64 <= 4.0 * t16, "proofs phase: 16 lets took {t16:.0} ms, 64 took {t64:.0} ms");
}

/// A module whose record has `n` function fields, and a lemma about a
/// value built of three copies of one: the work limit of the query that
/// proves the lemma's goal, and the work it took (`CHECKERS_SMT_TIME`).
#[cfg(target_os = "linux")]
fn function_fields_proof(dir: &Path, n: usize) -> (u64, u64) {
    let name = format!("fields{n}");
    let mut s = format!("module {name}\n\nrecord Model\n");
    for i in 0..n {
        s += &format!("    f{i}~(Nat -> Nat -> Option Nat)\n");
    }
    s += "    fuel~Nat\n\n\
          fn step m k j -> r : m~Model, k~Nat, j~Nat, r~Option Nat\n    match m.f0 k j\n        \
          Some l -> if l > k then Some l else None\n        None -> None\n\n\
          fn walk m k n -> r : m~Model, k~Nat, n~Nat, r~Nat\n    decreasing n\n    if n == 0\n        k\n    \
          else\n        match step m k n\n            Some l -> walk m l (n - 1)\n            None -> walk m k (n - 1)\n\n\
          fn twin m -> r : m~Model, r~Model\n    Model (\\k j -> if j < k then Some (k + j) else None)";
    for i in 1..n {
        s += &format!(" m.f{i}");
    }
    s += " m.fuel\n\nlemma grows m k : m~Model, k~Nat\n    ensures walk (twin (twin (twin m))) k 5 >= k\n";
    std::fs::write(dir.join(format!("{name}.ck")), s).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["check", "--no-cache", &format!("{name}.ck")])
        .current_dir(dir)
        .env("CHECKERS_SMT_TIME", "1")
        .env("CHECKERS_STD_CACHE", dir.join("std"))
        .output()
        .expect("run ckc");
    let err = String::from_utf8_lossy(&out.stderr);
    let said = format!("{}{err}", String::from_utf8_lossy(&out.stdout));
    assert!(said.contains(&format!("{name}.ck: 0 errors, 0 warnings")), "{name}: not every obligation proved:\n{said}");
    // `smt <ms> ms <bytes> bytes unsat rlimit <limit> used <work> <goal>`.
    err.lines()
        .filter(|l| l.starts_with("smt ") && l.contains(&format!("#{name}.twin")))
        .find_map(|l| {
            let w: Vec<&str> = l.split_whitespace().collect();
            (w.get(5) == Some(&"unsat")).then(|| (w[7].parse().unwrap(), w[9].parse().unwrap()))
        })
        .unwrap_or_else(|| panic!("{name}: no query proved the lemma in\n{err}"))
}

/// A function held in a record's field is a member of its type: applied
/// to values of its parameters' types, it gives a value of its result
/// type. That is a quantified fact for each field of each record value in
/// the query, and the weaker queries leave it out, as they leave out the
/// other functions' quantified postconditions: with them, each function
/// field made the lemma's proof search more, and a record of 10 or 40
/// fields needed the full query (1,158,966 and 1,226,825 work; with one
/// field, 998,676 in a weaker one). Without them, a weaker query proves it
/// with 591,208 and 552,810.
#[cfg(target_os = "linux")]
#[test]
fn function_fields_leave_a_weaker_query_proving() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-function-fields", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let proofs = [10, 40].map(|n| (n, function_fields_proof(&dir, n)));
    let _ = std::fs::remove_dir_all(&dir);
    for (n, (limit, work)) in proofs {
        assert!(limit < 6_000_000, "{n} function fields: the lemma needed the full query ({work} work)");
    }
}

/// The unknowns made checking a program that imports a module with a
/// constant of `n` pairs, and the solutions still held once it is
/// elaborated (`CHECKERS_UNKNOWNS=1`, counted after its imports load and
/// again once it is done): exact, and the same in every run.
fn literal_unknowns(dir: &Path, n: usize) -> (u64, u64) {
    let pairs: Vec<String> = (0..n).map(|i| format!("({i}, {})", i + 1)).collect();
    std::fs::write(dir.join("table.ck"), format!("module table\n\nexport let TABLE = [{}]\n", pairs.join(", "))).unwrap();
    std::fs::write(dir.join("main.ck"), "module main\n\nimport table\n\nexport fn count n -> r : n~Nat, r~Nat\n    n + len table.TABLE\n").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["check", "--no-cache", "main.ck"])
        .current_dir(dir)
        .env("CHECKERS_UNKNOWNS", "1")
        .output()
        .expect("run ckc");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{n} pairs: ckc failed:\n{err}{}", String::from_utf8_lossy(&out.stdout));
    // `unknowns: <made> made, <held> solutions held`, the last once the
    // program is elaborated.
    let last = err.lines().filter_map(|l| l.strip_prefix("unknowns: ")).next_back().unwrap_or_else(|| panic!("{n} pairs: no count of unknowns in\n{err}"));
    let num = |s: &str| s.split_whitespace().next().unwrap().parse::<u64>().unwrap();
    let (made, held) = last.split_once(", ").unwrap();
    (num(made), num(held))
}

/// A solved unknown nothing refers to holds nothing: every unknown made
/// elaborating a module kept its solution for as long as checking ran, so
/// the memory the state held grew with the unknowns made, though a
/// module's terms keep only some of them (a constant's literal, each of
/// its elements' types, none). The standard library alone left 13,400
/// solutions held, 81 MB of the 565 MB held once `smt/main.ck`'s imports
/// were loaded. Now those nothing refers to are released once the imports
/// are loaded and once the program is elaborated: 3 of each element's
/// unknowns are made, and none of their solutions held.
#[test]
fn an_imported_literal_holds_no_solutions() {
    let dir = std::env::temp_dir().join(format!("checkers-scaling-{}-unknowns", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (small, large) = (500, 2000);
    let (made_small, held_small) = literal_unknowns(&dir, small);
    let (made_large, held_large) = literal_unknowns(&dir, large);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(made_large >= made_small + (large - small) as u64, "{small} pairs made {made_small} unknowns, {large} made {made_large}: fewer than one for each pair added");
    assert!(
        held_large <= held_small,
        "{small} pairs left {held_small} solutions held, {large} left {held_large}: {} for each pair added",
        (held_large - held_small) as f64 / (large - small) as f64
    );
}
