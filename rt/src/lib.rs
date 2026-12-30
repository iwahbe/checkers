//! The Checkers runtime (M8, SPEC §14).
//!
//! Native code represents every value as one 64-bit word (#573) and calls
//! this library for everything it doesn't do inline: allocation and freeing
//! (#567), big integers, builtins, `format`, behaviours and the scheduler,
//! and runtime errors with the interpreter's messages (#568). `num` and the
//! scheduler are also used by the interpreter.

pub mod apply;
pub mod array;
pub mod behav;
pub mod blocking;
pub mod builtins;
pub mod confine;
pub mod desc;
pub mod entry;
pub mod fiber;
pub mod io;
pub mod num;
pub mod obj;
pub mod ops;
pub mod overflow;
pub mod poll;
pub mod prog;
pub mod sched;
pub mod size;
pub mod word;

pub use prog::{bug, fatal};

/// This build of the runtime: a digest of what it was built from
/// (`build.rs`). The static library has the symbol `ck_runtime_<BUILD>`, so
/// `ckc` links programs with the library built with it, and no other.
pub const BUILD: &str = env!("CHECKERS_RT_BUILD");
/// Where Cargo ran the build script: the static library is built beside it.
pub const BUILD_OUT_DIR: &str = env!("CHECKERS_RT_OUT_DIR");
include!(concat!(env!("OUT_DIR"), "/build_id.rs"));

/// Every runtime function native code may call, by symbol, for the JIT.
pub fn symbols() -> Vec<(&'static str, *const u8)> {
    let mut v: Vec<(&'static str, *const u8)> = vec![
        ("ck_alloc", word::ck_alloc as *const u8),
        ("ck_tick", prog::ck_tick as *const u8),
        ("ck_rc_atomic", word::ck_rc_atomic as *const u8),
        ("ck_free", word::ck_free as *const u8),
        ("ck_dup", word::ck_dup as *const u8),
        ("ck_drop", word::ck_drop as *const u8),
        ("ck_add", ops::ck_add as *const u8),
        ("ck_sub", ops::ck_sub as *const u8),
        ("ck_natsub", ops::ck_natsub as *const u8),
        ("ck_mul", ops::ck_mul as *const u8),
        ("ck_div", ops::ck_div as *const u8),
        ("ck_rem", ops::ck_rem as *const u8),
        ("ck_neg", ops::ck_neg as *const u8),
        ("ck_cmp", ops::ck_cmp as *const u8),
        ("ck_eq", ops::ck_eq as *const u8),
        ("ck_ne", ops::ck_ne as *const u8),
        ("ck_concat", ops::ck_concat as *const u8),
        ("ck_concat_own", ops::ck_concat_own as *const u8),
        ("ck_concat_into_right", ops::ck_concat_into_right as *const u8),
        ("ck_concat_push_own", ops::ck_concat_push_own as *const u8),
        ("ck_concat_all_own", ops::ck_concat_all_own as *const u8),
        ("ck_concat_all", ops::ck_concat_all as *const u8),
        ("ck_concat_push", ops::ck_concat_push as *const u8),
        ("ck_concat_after", ops::ck_concat_after as *const u8),
        ("ck_concat_after_all", ops::ck_concat_after_all as *const u8),
        ("ck_len", ops::ck_len as *const u8),
        ("ck_chars", ops::ck_chars as *const u8),
        ("ck_index", ops::ck_index as *const u8),
        ("ck_big_lit", ops::ck_big_lit as *const u8),
        ("ck_fail", prog::ck_fail as *const u8),
        ("ck_error", prog::ck_error as *const u8),
        ("ck_nomatch", prog::ck_nomatch as *const u8),
        ("ck_caf", prog::ck_caf as *const u8),
        ("ck_apply", apply::ck_apply as *const u8),
        ("ck_apply_tail", apply::ck_apply_tail as *const u8),
        ("ck_when", behav::ck_when as *const u8),
        ("ck_par", behav::ck_par as *const u8),
        ("ck_tuple_flat", ops::ck_tuple_flat as *const u8),
        ("ck_tuple_rest", ops::ck_tuple_rest as *const u8),
        ("ck_array_of", array::ck_array_of as *const u8),
        ("ck_string_of", builtins::string::ck_string_of as *const u8),
        ("ck_type_apply", desc::ck_type_apply as *const u8),
        ("ck_aot_main", entry::ck_aot_main as *const u8),
    ];
    v.extend(builtins::addresses());
    v.push(("ck_ascii", word::ASCII.as_ptr() as *const u8));
    v
}
