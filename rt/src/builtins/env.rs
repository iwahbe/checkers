//! Builtins of the process environment (`std.env`). Names, values and paths
//! are the operating system's bytes, never decoded (§13.4).

#[allow(unused_imports)]
use super::*;
use std::ffi::OsStr;
use std::os::unix::ffi::{OsStrExt, OsStringExt};

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.env.get", "ckb_env_get", ckb_env_get),
    ("std.env.executable", "ckb_env_executable", ckb_env_executable),
];

// A name that can't be set (empty, or with `=` or a NUL byte) is not set.
builtin!(ckb_env_get, |a| {
    let name = b(a[0]);
    if name.is_empty() || name.contains(&b'=') || name.contains(&0) || a[1] == CAP_ENV_EMPTY {
        return none();
    }
    match std::env::var_os(OsStr::from_bytes(&name)) {
        Some(v) => some(new_bytes(&v.into_vec())),
        None => none(),
    }
});

builtin!(ckb_env_executable, |a| match std::env::current_exe() {
    _ if a[0] == CAP_ENV_EMPTY => none(),
    Ok(p) => some(new_bytes(&p.into_os_string().into_vec())),
    Err(_) => none(),
});
