//! Builtins of the prelude (`std.prelude`).

#[allow(unused_imports)]
use super::*;

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.prelude.string_le", "ckb_string_le", ckb_string_le),
    ("std.prelude.valid_utf8", "ckb_valid_utf8", ckb_valid_utf8),
    ("std.prelude.array_rest", "ckb_array_rest", ckb_array_rest),
    ("std.prelude.string_first", "ckb_string_first", ckb_string_first),
    ("std.prelude.string_rest", "ckb_string_rest", ckb_string_rest),
    ("std.prelude.size", "ckb_size", ckb_size),
    ("std.prelude.array_slice", "ckb_array_slice_of", ckb_array_slice_of),
    ("std.prelude.string_prefix", "ckb_string_prefix", ckb_string_prefix),
];

// `size x`: how many elements `x` holds, by its type's descriptor (§5.3).
builtin!(ckb_size, |a| of_num(crate::size::size(a[1], &crate::desc::Ty::of_word(a[0]))));

// Whether bytes are UTF-8: what every string is (#170).
builtin!(ckb_valid_utf8, |a| bool_w(std::str::from_utf8(&b(a[0])).is_ok()));

// Strings are ordered by their bytes, which for UTF-8 is the order of their
// characters' scalar values (#625).
builtin!(ckb_string_le, |a| bool_w(s(a[0]).as_bytes() <= s(a[1]).as_bytes()));

// All but the first element of a non-empty array: a slice sharing its
// storage (`Seq`'s instance for arrays, #169); an unshared slice moved
// forward in place (`OWNING`).
builtin!(ckb_array_rest, |a| crate::array::advance(a[0], 1));

// A non-empty string's first character, decoded (`Seq`'s instance for
// strings, #169).
builtin!(ckb_string_first, |a| match s(a[0]).chars().next() {
    Some(c) => nat(c as usize),
    None => bug("string_first of the empty string"),
});

// All but a non-empty string's first character: a slice sharing its bytes
// (`Seq`'s instance for strings, #169); an unshared slice moved forward in
// place (`OWNING`).
builtin!(ckb_string_rest, |a| {
    let w = s_obj(a[0]);
    match s(w).chars().next() {
        Some(c) if c.len_utf8() < blob(w).len() => crate::array::advance(w, c.len_utf8()),
        Some(c) => crate::array::slice(w, c.len_utf8(), blob(w).len()),
        None => bug("string_rest of the empty string"),
    }
});

// Elements `i` to `j` of an array: a slice sharing its storage (`Seq`'s
// `span` for arrays).
builtin!(ckb_array_slice_of, |a| crate::array::slice(a[0], n(a[1]), n(a[2])));

// The first `k` bytes of a string, sharing them (`Seq`'s `span` for
// strings). Its only caller cuts where `uncons` stopped, so a character
// starts at `k`: checked, as the prover can't show the prefix is UTF-8.
builtin!(ckb_string_prefix, |a| {
    let w = s_obj(a[0]);
    let k = n(a[1]);
    let bytes = blob(w);
    if k < bytes.len() && bytes[k] & 0xC0 == 0x80 {
        bug("string_prefix inside a character");
    }
    crate::array::slice(w, 0, k)
});
