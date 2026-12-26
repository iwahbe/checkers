//! Builtins of arrays (`std.collection.array`, #624). Each gets its element type's
//! layout first (a type argument's word, `array::Layout::of_word`).

#[allow(unused_imports)]
use super::*;
use crate::array::{self, Layout};

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.collection.array.array_empty", "ckb_array_empty", ckb_array_empty),
    ("std.collection.array.array_one", "ckb_array_one", ckb_array_one),
    ("std.collection.array.repeat", "ckb_array_repeat", ckb_array_repeat),
    ("std.collection.array.set", "ckb_array_set", ckb_array_set),
    ("std.collection.array.slice", "ckb_array_slice", ckb_array_slice),
    ("std.collection.array.concat", "ckb_array_concat", ckb_array_concat),
    ("std.collection.array.reverse", "ckb_array_reverse", ckb_array_reverse),
    ("std.collection.array.init", "ckb_array_init", ckb_array_init),
    ("std.collection.array.map", "ckb_array_map", ckb_array_map),
    ("std.collection.array.array_rest", "ckb_array_rest", ckb_array_rest),
    ("std.collection.array.array_slice", "ckb_array_slice_of", ckb_array_slice_of),
];

builtin!(ckb_array_empty, |a| array::of(Layout::of_word(a[0]), &[]));

builtin!(ckb_array_one, |a| array::of(Layout::of_word(a[0]), &a[1..]));

builtin!(ckb_array_repeat, |a| array::repeat(Layout::of_word(a[0]), count(a[1]), a[2]));

builtin!(ckb_array_set, |a| array::set(a[1], n(a[2]), a[3]));

builtin!(ckb_array_slice, |a| array::slice(a[1], n(a[2]), n(a[3])));

builtin!(ckb_array_concat, |a| {
    let mut items = Vec::new();
    for part in list_items(a[1]) {
        items.extend(array::items(part));
    }
    array::from_items(Layout::of_word(a[0]), items)
});

builtin!(ckb_array_reverse, |a| array::reverse(a[1]));

// `init n f`: element `i` is `f i`, laid out for its type (`a[0]`).
builtin!(ckb_array_init, |a| array::build(Layout::of_word(a[0]), count(a[1]), |i| crate::apply::apply(dup(a[2]), vec![nat(i)])));

// `map f xs`: the result laid out for `b` (`a[1]`; `a[0]` is `xs`'s).
builtin!(ckb_array_map, |a| {
    let (f, xs) = (a[2], a[3]);
    array::build(Layout::of_word(a[1]), array::len(xs), |i| crate::apply::apply(dup(f), vec![array::get(xs, i)]))
});

// All but the first element of a non-empty array: a slice sharing its
// storage (`Seq`'s instance for arrays, #169); an unshared slice moved
// forward in place (`OWNING`).
builtin!(ckb_array_rest, |a| crate::array::advance(a[1], 1));

// Elements `i` to `j` of an array: a slice sharing its storage (`Seq`'s
// `span` for arrays).
builtin!(ckb_array_slice_of, |a| crate::array::slice(a[1], n(a[2]), n(a[3])));
