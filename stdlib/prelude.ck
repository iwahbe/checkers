# prelude.ck — what every program has without an import: the names this
# module re-exports. The standard library's own modules import what they
# use instead.
module std.prelude

# The built-in types, and their constructors.
export import std.core (Type, Int, Nat, U8, U16, U32, U64, I8, I32, I64, Char, Bool, True, False, Unit, Pair, Option, Some, None, Result, Ok, Err, Size)
export import std.collection.list (List, Nil, Cons)
export import std.collection.array (Bytes, Array)
export import std.string (String)
# Functions on them.
export import std.core (not, size, the)
export import std.string (valid_utf8)
# Comparisons: `==`, `<=` and the order's laws.
export import std.core (Eq, Ord, le, trans, total, antisym, refl)
# Arithmetic: `+`, `-`, `*`, unary `-`, and `Monoid`'s laws (its `assoc`,
# not `Monad`'s, which is `Monad.assoc`).
export import std.core (Add, Sub, Mul, Neg, Monoid, add, sub, mul, neg, zero, assoc, zero_add, add_zero)
# Sequences and the patterns `[]` and `x :: rest`.
export import std.seq (Seq, Build, View, Split, len, uncons, len_uncons, at_least, split_at, contains, contains_uncons, count, count_uncons, take, drop, split_while, take_while, drop_while, split_until, take_until, drop_until, split, all, any, all_contains, any_contains)
export import std.core (Functor, fmap, fmap_id, fmap_comp)
export import std.monad (Applicative, pure, map2, map2_pure, map2_pure_left, map2_pure_right, map2_assoc, traverse, traverse_def)
export import std.monad (Monad, bind, left_id, right_id, map2_bind, funext, bind_ext, sequence, traverse_option, traverse_result)
