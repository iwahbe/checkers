//! Builtins of running tests (`std.testing`, SPEC §17).

#[allow(unused_imports)]
use super::*;
use std::os::unix::ffi::OsStringExt;
use std::sync::atomic::{AtomicU64, Ordering};

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.testing.random", "ckb_testing_random", ckb_testing_random),
    ("std.testing.empty_env", "ckb_testing_empty_env", ckb_testing_empty_env),
    ("std.testing.temp_dir", "ckb_testing_temp_dir", ckb_testing_temp_dir),
    ("std.testing.remove_dir", "ckb_testing_remove_dir", ckb_testing_remove_dir),
    ("std.testing.append_file", "ckb_testing_append_file", ckb_testing_append_file),
    ("std.testing.fresh_seed", "ckb_testing_fresh_seed", ckb_testing_fresh_seed),
    ("std.testing.deadline", "ckb_testing_deadline", ckb_testing_deadline),
];

/// The exit code of a test's process that ran past its timeout.
pub const TIMED_OUT: i32 = 124;

/// SplitMix64's step (Steele, Lea and Flood 2014): each output of a
/// counter, well mixed.
fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

// The choice at a position, from a seed (any integer: its low 64 bits).
builtin!(ckb_testing_random, |a| {
    let seed = num_of(a[0]).big();
    let low = (seed & num_bigint::BigInt::from(u64::MAX)).to_u64_digits().1.first().copied().unwrap_or(0);
    let pos = to_usize(a[1]).unwrap_or(usize::MAX) as u64;
    let v = mix(mix(low).wrapping_add(pos.wrapping_mul(0x9e3779b97f4a7c15)));
    of_num(crate::num::Num::S(v as i128))
});

// An environment with no variables (`std.env` reads none through it).
builtin!(ckb_testing_empty_env, |_a| CAP_ENV_EMPTY);

static DIRS: AtomicU64 = AtomicU64::new(0);

// A new directory in the system's temporary directory, its path.
builtin!(ckb_testing_temp_dir, |_a| crate::fiber::blocking(|| {
    let base = std::env::temp_dir();
    let pid = std::process::id();
    loop {
        let k = DIRS.fetch_add(1, Ordering::Relaxed);
        let p = base.join(format!("checkers-test-{pid}-{k}"));
        match std::fs::create_dir(&p) {
            Ok(()) => return ok(new_bytes(&p.into_os_string().into_vec())),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return err(describe_io(&e)),
        }
    }
}));

// A directory removed, with everything in it.
builtin!(ckb_testing_remove_dir, |a| match path(a[1], &b(a[0])) {
    Err(e) => err(e),
    Ok(Place::Path(p)) => crate::fiber::blocking(move || match std::fs::remove_dir_all(&p) {
        Ok(()) => ok(UNIT),
        Err(e) => err(describe_io(&e)),
    }),
    Ok(_) => err(io_err("only the whole file system removes a test's directory")),
});

// Bytes added to the end of a file, made if missing, in one write: a
// process ended by its deadline leaves the file as it was before or after.
builtin!(ckb_testing_append_file, |a| match path(a[2], &b(a[0])) {
    Err(e) => err(e),
    Ok(Place::Path(p)) => {
        let bytes = b(a[1]).to_vec();
        crate::fiber::blocking(move || {
            use std::io::Write;
            let r = std::fs::OpenOptions::new().create(true).append(true).open(&p).and_then(|mut f| f.write_all(&bytes));
            match r {
                Ok(()) => ok(UNIT),
                Err(e) => err(describe_io(&e)),
            }
        })
    }
    Ok(_) => err(io_err("only the whole file system writes a test's report")),
});

// A seed no other run is likely to have: the time and the process.
builtin!(ckb_testing_fresh_seed, |_a| {
    let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos() as u64).unwrap_or(0);
    let v = mix(t ^ mix(std::process::id() as u64)) >> 1;
    of_num(crate::num::Num::S(v as i128))
});

// After `ms` milliseconds, the process ends, however its behaviours are
// running: a thread of its own waits.
builtin!(ckb_testing_deadline, |a| {
    let ms = u64::try_from(num_of(a[0]).big()).unwrap_or(u64::MAX);
    std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_millis(ms));
        let _ = std::io::stdout().flush();
        eprintln!("checkers runtime: the test ran past its timeout");
        std::process::exit(TIMED_OUT);
    });
    UNIT
});
