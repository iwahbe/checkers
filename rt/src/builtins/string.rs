//! Builtins of strings (`std.string`).

#[allow(unused_imports)]
use super::*;

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.string.from_chars", "ckb_from_chars", ckb_from_chars),
    ("std.string.from_char", "ckb_from_char", ckb_from_char),
    ("std.string.bytes", "ckb_string_bytes", ckb_string_bytes),
    ("std.string.concat", "ckb_string_concat", ckb_string_concat),
    ("std.string.from_utf8", "ckb_from_utf8", ckb_from_utf8),
    ("std.string.debug", "ckb_debug", ckb_debug),
    ("std.string.string_le", "ckb_string_le", ckb_string_le),
    ("std.string.valid_utf8", "ckb_valid_utf8", ckb_valid_utf8),
    ("std.string.string_first", "ckb_string_first", ckb_string_first),
    ("std.string.string_rest", "ckb_string_rest", ckb_string_rest),
    ("std.string.string_prefix", "ckb_string_prefix", ckb_string_prefix),
];

// `debug x` (#126): `x` as Checkers source.
builtin!(ckb_debug, |a| new_str(&crate::ops::show_typed(a[1], &crate::desc::Ty::of_word(a[0]), 0)));

builtin!(ckb_from_chars, |a| {
    let st: String = list_items(a[0]).into_iter().map(ch).collect();
    new_str(&st)
});

/// `[c1, …, cn]`, a string: its characters (borrowed).
///
/// # Safety
/// `p` points to `n` words, each a character.
#[no_mangle]
pub unsafe extern "C" fn ck_string_of(p: *const W, n: u64) -> W {
    new_text(args(p, n).iter().map(|c| ch(*c)))
}

builtin!(ckb_from_char, |a| {
    if is_int(a[0]) {
        if let Some(s) = u32::try_from(int_of(a[0])).ok().and_then(ascii_str) {
            return s;
        }
    }
    new_str(ch(a[0]).encode_utf8(&mut [0; 4]))
});

// A string is stored as its bytes (#170): the same object.
builtin!(ckb_string_bytes, |a| dup(s_obj(a[0])));

builtin!(ckb_string_concat, |a| {
    let parts = list_items(a[0]);
    let mut out = String::with_capacity(parts.iter().map(|p| s(*p).len()).sum());
    for p in parts {
        out.push_str(s(p));
    }
    new_str(&out)
});

// Bytes that are UTF-8 are a string as they are (#170): the same object,
// if it is a bytes object.
builtin!(ckb_from_utf8, |a| match std::str::from_utf8(&b(a[0])) {
    Ok(_) => some(bytes_obj(a[0])),
    Err(_) => none(),
});

// Whether bytes are UTF-8: what every string is (#170).
builtin!(ckb_valid_utf8, |a| bool_w(std::str::from_utf8(&b(a[0])).is_ok()));

// Strings are ordered by their bytes, which for UTF-8 is the order of their
// characters' scalar values (#625).
builtin!(ckb_string_le, |a| bool_w(s(a[0]).as_bytes() <= s(a[1]).as_bytes()));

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
