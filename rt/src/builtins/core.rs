//! Builtins of `std.core`.

#[allow(unused_imports)]
use super::*;

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.core.size", "ckb_size", ckb_size),
];

// `size x`: how many elements `x` holds, by its type's descriptor (§5.3).
builtin!(ckb_size, |a| of_num(crate::size::size(a[1], &crate::desc::Ty::of_word(a[0]))));
