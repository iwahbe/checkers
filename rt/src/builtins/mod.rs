//! The standard library's `__builtin` functions for native code, one file
//! per module. Runtime errors are reported as #568 describes.

use crate::num::Decimal;
use crate::obj::*;
use crate::prog::*;
use crate::word::*;
use std::io::Write;
use crate::confine::{Place, Root};
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;
use std::sync::Mutex;

macro_rules! builtin {
    ($name:ident, |$a:ident| $body:expr) => {
        #[no_mangle]
        pub extern "C" fn $name(p: *const W, n: u64) -> W {
            let $a = args(p, n);
            $body
        }
    };
}

pub mod terminal;
pub mod files;
pub mod bytes;
pub mod string;
pub mod utf8;
#[path = "char.rs"]
pub mod chars;
pub mod decimal;
pub mod bag;
pub mod cown;
pub mod future;
pub mod array;
pub mod env;
pub mod proc;
pub mod net;
pub mod time;
pub mod core;
pub mod hint;
pub mod testing;

/// A builtin: its standard-library name (`std.terminal.print_line`), its
/// symbol, and its function. Each takes its kept (non-erased) arguments as
/// a borrowed array and returns an owned word.
pub type Builtin = (&'static str, &'static str, extern "C" fn(*const W, u64) -> W);

/// Every module's builtins (SPEC §16.3).
pub const MODULES: &[&[Builtin]] = &[
    terminal::TABLE,
    files::TABLE,
    bytes::TABLE,
    string::TABLE,
    utf8::TABLE,
    chars::TABLE,
    decimal::TABLE,
    bag::TABLE,
    cown::TABLE,
    future::TABLE,
    array::TABLE,
    env::TABLE,
    proc::TABLE,
    net::TABLE,
    time::TABLE,
    core::TABLE,
    hint::TABLE,
    testing::TABLE,
];

/// Builtins that get their type parameters' words: `std.collection.array`'s, as
/// element layouts (#624); `debug` and `size`, as their type's descriptor
/// (#170, §5.3).
pub fn keeps_types(name: &str) -> bool {
    name.starts_with("std.collection.array.") || name == "std.string.debug" || name == "std.core.size"
}

/// Builtins called through their wrapper function, which owns its
/// arguments, so they can update an unshared argument in place (#624):
/// setting an element, moving a slice forward (`Seq`'s `uncons`), and
/// adding a value to a bag (`bag.of`).
pub const OWNING: &[&str] = &["ckb_array_set", "ckb_array_rest", "ckb_string_rest", "ckb_bag_add"];

/// Builtins that compute a value and nothing else, and can't fail where
/// they are called (their callers establish their preconditions first):
/// a `let` of one may be moved to where it is used (`float_in`, SPEC §14).
pub const PURE: &[&str] = &["ckb_array_rest", "ckb_string_first", "ckb_string_rest", "ckb_array_slice_of", "ckb_from_char"];

/// The builtins with effects (SPEC §8): each reads or changes the world
/// outside the program, the clock or the scheduler. In the standard library
/// each returns an action, `Io t` (`tests/std.rs` checks), and in native
/// code takes one more argument, the world (`WORLD`), which only the
/// runtime has: so none runs while a program is compiled.
pub const EFFECTS: &[&str] = &[
    "std.cown.new",
    "std.env.get",
    "std.env.executable",
    "std.files.read",
    "std.files.write",
    "std.files.open",
    "std.files.create",
    "std.files.close",
    "std.files.read_line",
    "std.files.write_line",
    "std.files.list",
    "std.files.create_dirs",
    "std.files.read_some",
    "std.files.read_exactly",
    "std.files.read_rest",
    "std.files.write_bytes",
    "std.files.flush",
    "std.future.fork",
    "std.future.join",
    "std.net.os_listen",
    "std.net.os_accept",
    "std.net.os_local",
    "std.net.os_close_listener",
    "std.net.os_connect",
    "std.net.os_read",
    "std.net.os_write",
    "std.net.os_shutdown_write",
    "std.net.os_close",
    "std.net.os_peer",
    "std.net.os_local_of",
    "std.net.os_configure",
    "std.net.os_resolve",
    "std.net.stopper",
    "std.net.conn_stopper",
    "std.net.stop",
    "std.proc.exec",
    "std.proc.run",
    "std.proc.spawn",
    "std.proc.wait",
    "std.proc.killer",
    "std.proc.kill",
    "std.terminal.print_line",
    "std.terminal.eprint_line",
    "std.terminal.read_all",
    "std.terminal.read_line",
    "std.terminal.write",
    "std.terminal.write_bytes",
    "std.terminal.ewrite",
    "std.terminal.ewrite_bytes",
    "std.terminal.stdin",
    "std.terminal.stdout",
    "std.terminal.stderr",
    "std.time.monotonic",
    "std.time.sleep_ns",
    "std.testing.fresh_seed",
    "std.testing.deadline",
    "std.testing.temp_dir",
    "std.testing.remove_dir",
    "std.testing.append_file",
];

/// Every builtin.
pub fn all() -> impl Iterator<Item = &'static Builtin> {
    MODULES.iter().flat_map(|t| t.iter())
}

/// The symbol of the builtin called `name`.
pub fn symbol(name: &str) -> Option<&'static str> {
    all().find(|b| b.0 == name).map(|b| b.1)
}

/// The address of each builtin, for the JIT.
pub fn addresses() -> Vec<(&'static str, *const u8)> {
    let mut v: Vec<(&'static str, *const u8)> = all().map(|b| (b.1, b.2 as *const u8)).collect();
    v.sort_by_key(|x| x.0);
    v.dedup_by_key(|x| x.0);
    v
}

pub(crate) fn args<'a>(p: *const W, n: u64) -> &'a [W] {
    if n == 0 {
        &[]
    } else {
        unsafe { std::slice::from_raw_parts(p, n as usize) }
    }
}

pub(crate) fn s(w: W) -> &'static str {
    if !is_kind(w, K_BYTES) {
        bug("expected a string");
    }
    str_of(w)
}

/// A string's object (borrowed), checked.
pub(crate) fn s_obj(w: W) -> W {
    s(w);
    w
}

/// An `Array U8`'s bytes, read by its header (§14, *Arrays*): a bytes
/// object's own, or, for an array stored another way (its element type a
/// refinement implying `U8`'s, or computed from a value), its elements.
pub(crate) fn b(w: W) -> std::borrow::Cow<'static, [u8]> {
    if is_kind(w, K_BYTES) {
        return std::borrow::Cow::Borrowed(blob(w));
    }
    if !crate::array::is_array(w) {
        bug("expected bytes");
    }
    std::borrow::Cow::Owned((0..crate::array::len(w)).map(|i| byte(crate::array::get(w, i))).collect())
}

/// An element of an `Array U8`: a small integer below 256.
fn byte(x: W) -> u8 {
    to_usize(x).and_then(|n| u8::try_from(n).ok()).unwrap_or_else(|| bug("an `Array U8` element out of range"))
}

/// An `Array U8` as a bytes object (a new reference): itself, if it is one.
pub(crate) fn bytes_obj(w: W) -> W {
    match b(w) {
        std::borrow::Cow::Borrowed(_) => dup(w),
        std::borrow::Cow::Owned(v) => new_bytes(&v),
    }
}

/// A number a precondition bounds by a length, so it fits in a word.
pub(crate) fn n(w: W) -> usize {
    to_usize(w).unwrap_or_else(|| bug("a number out of range"))
}

/// A count or position that no precondition bounds. One no machine word
/// holds becomes the largest one: making that many elements is out of memory
/// (#667), reading that many bytes reads what there is, and no byte string
/// has that position (#661).
pub(crate) fn count(w: W) -> usize {
    to_usize(w).unwrap_or(usize::MAX)
}

pub(crate) fn ch(w: W) -> char {
    u32::try_from(n(w)).ok().and_then(char::from_u32).unwrap_or_else(|| bug("not a Unicode scalar value"))
}

/// The operating system's message as an `IoError`.
pub(crate) fn describe_io(e: &std::io::Error) -> W {
    new_obj(Obj::IoErr(io_message(e)))
}

/// The operating system's message, without Rust's " (os error N)" suffix.
pub(crate) fn io_message(e: &std::io::Error) -> String {
    let s = e.to_string();
    match s.find(" (os error") {
        Some(k) => s[..k].to_string(),
        None => s,
    }
}

/// A line read from a stream (`crate::io::read_line_bytes`), as
/// `Result IoError (Option Bytes)`.
pub(crate) fn line_result(r: std::io::Result<Option<Vec<u8>>>) -> W {
    match r {
        Ok(Some(l)) => ok(some(new_bytes(&l))),
        Ok(None) => ok(none()),
        Err(e) => err(describe_io(&e)),
    }
}

pub(crate) fn io_err(m: &str) -> W {
    new_obj(Obj::IoErr(m.to_string()))
}

/// Where a path leads under an `Fs` capability (§13.4): a confined one's
/// paths are resolved beneath its directory when they are opened
/// (`crate::confine`). A path is the operating system's bytes, never
/// decoded.
pub(crate) fn path(fs: W, p: &[u8]) -> Result<Place, W> {
    match obj(fs) {
        Some(Obj::Fs(root)) => Ok(Place::Beneath(root.clone(), p.to_vec())),
        _ if fs == CAP_FS => Ok(Place::Path(PathBuf::from(std::ffi::OsStr::from_bytes(p)))),
        _ => Err(io_err("not a file system capability")),
    }
}

pub(crate) fn file_result(r: std::io::Result<std::fs::File>, write: bool) -> W {
    match r {
        Ok(f) => {
            // Their system calls don't hold a behaviour's thread (#607).
            let st = if write {
                FileState::Write(Box::new(std::io::BufWriter::with_capacity(1 << 16, crate::fiber::BlockingWrite(f))))
            } else {
                FileState::Read(Box::new(std::io::BufReader::with_capacity(1 << 16, crate::fiber::BlockingRead(f))))
            };
            ok(new_file(st))
        }
        Err(e) => err(describe_io(&e)),
    }
}

/// Using a `File` the way it wasn't opened for.
fn misuse(m: &str) -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidInput, m)
}

/// For operations whose type has no error: misuse is a runtime error, any
/// other error the end of input (reading) or nothing (writing), as before.
pub(crate) fn fail_on(op: &str, e: &std::io::Error) {
    if e.kind() == std::io::ErrorKind::InvalidInput {
        error(NO_OWNER, &format!("`{op}`: {e}"))
    }
}

pub(crate) fn new_file(st: FileState) -> W {
    new_obj(Obj::File(Mutex::new(Some(st))))
}

/// Read from a `File` (or report why it can't be read).
pub(crate) fn reading<T>(w: W, f: impl FnOnce(&mut dyn std::io::BufRead) -> std::io::Result<T>) -> std::io::Result<T> {
    let mut g = file(w).lock().unwrap_or_else(|e| e.into_inner());
    match &mut *g {
        Some(FileState::Read(r)) => f(&mut **r),
        Some(FileState::Stdin) => crate::io::with_stdin(f),
        Some(_) => Err(misuse("this file is open for writing, not reading")),
        None => Err(misuse("this file is closed")),
    }
}

/// Write to a `File` (or report why it can't be written).
pub(crate) fn writing<T>(w: W, f: impl FnOnce(&mut dyn Write) -> std::io::Result<T>) -> std::io::Result<T> {
    let mut g = file(w).lock().unwrap_or_else(|e| e.into_inner());
    match &mut *g {
        Some(FileState::Write(wr)) => f(&mut **wr),
        Some(FileState::Stdout) => f(&mut *crate::io::stdout()),
        Some(FileState::Stderr) => crate::io::with_stderr(f),
        Some(_) => Err(misuse("this file is open for reading, not writing")),
        None => Err(misuse("this file is closed")),
    }
}

pub(crate) fn file<'a>(w: W) -> &'a Mutex<Option<FileState>> {
    match obj(w) {
        Some(Obj::File(f)) => f,
        _ => bug("expected a file"),
    }
}
