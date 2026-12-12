//! Builtins of lists (`std.collection.list`).

#[allow(unused_imports)]
use super::*;

/// Each builtin: its standard-library name, symbol and function. A list's
/// bag is made as any bag is (`std.bag`'s).
pub const TABLE: &[Builtin] = &[
    ("std.collection.list.bag", "ckb_bag_of", super::bag::ckb_bag_of),
];
