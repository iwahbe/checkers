# core.ck — the built-in types and the classes the compiler knows by name.
# `std.prelude` re-exports them, so every program has them without an import.
module std.core

# The type of types: `a~Type` says that `a` is a type, so `List a` is a
# list of any type `a`. Built into the compiler.
export abstract enum Type

# Built-in types; their values come from literals and primitives.
export abstract enum Int

# Text: immutable bytes that are valid UTF-8. A string is stored as its
# bytes, so `s.bytes` costs nothing, and the prover sees it as them.
export record String
    bytes~Bytes, valid_utf8 bytes

# Whether `b` is well-formed UTF-8 (RFC 3629): no overlong forms, no
# surrogates, nothing above U+10FFFF.
export fn valid_utf8 b -> r : b~Bytes, r~Bool
    __builtin

check valid_utf8 b"h\xE2\x82\xAC" and valid_utf8 b""
check not (valid_utf8 b"\xC0\x80") and not (valid_utf8 b"\xED\xA0\x80") and not (valid_utf8 b"\x80")
# An immutable array: `len xs` and `xs[i]` take constant time. Arrays of
# fixed-width numbers are packed; `std.array` has its functions.
export abstract enum Array +a : a~Type

# `False` or `True`.
export enum Bool
    False
    True

# The type with one value, `()`.
export type Unit = u~()

# A value of type `a`, or nothing.
export enum Option a : a~Type
    None
    Some x : x~a

# An error of type `e` (`Err`) or a value of type `a` (`Ok`): the error comes first.
export enum Result e a : e~Type, a~Type
    Ok x  : x~a
    Err x : x~e

# An immutable singly linked list: `[]` or `x :: xs`.
export enum List a : a~Type
    Nil
    Cons x xs : x~a, xs~List a

# The natural numbers are a refinement of the integers.
export type Nat = n~Int, n >= 0

# Fixed-width numbers are refinements of Nat and Int.
export type U8 = n~Nat, n < 256

# A sequence of bytes, immutable: an array of `U8`, packed.
# `src[i]` is the byte at `i`.
export type Bytes = b~Array U8

# An unsigned 16-bit number.
export type U16 = n~Nat, n < 65536
# An unsigned 32-bit number.
export type U32 = n~Nat, n < 4294967296
# An unsigned 64-bit number.
export type U64 = n~Nat, n < 18446744073709551616
# A signed 8-bit number.
export type I8 = n~Int, -128 <= n, n < 128
# A signed 32-bit number.
export type I32 = n~Int, -2147483648 <= n, n < 2147483648
# A signed 64-bit number.
export type I64 = n~Int, -9223372036854775808 <= n, n < 9223372036854775808

# A Unicode scalar value.
export type Char = n~Nat, n < 0x110000, (n < 0xD800 or 0xE000 <= n)

# Logical negation.
export transparent fn not b -> r : b~Bool, r~Bool
    if b then False else True

# ── Equality ─────────────────────────────────────────────────────────────────

# Values that compare with `==` and `!=`. Generic code that compares values
# of a type it doesn't know needs this clause on that type. A type has it
# when its values compare: the built-in types that compare, and a tuple,
# record or enum whose fields' types all have it. Functions, actions,
# capabilities, cowns, futures, files and process handles don't. Outside its
# module, an abstract type has it only where its module declares
# `instance Eq T`. `==` compares values part by part: an instance writes
# nothing.
export class Eq a

# ── Order ────────────────────────────────────────────────────────────────────

# A total order: `le x y` says `x` comes before `y`, or with it. Sorting
# (`list.sort`, `array.sort`) uses one. Each instance proves the lemmas.
export class Ord a : Eq a
    # Whether `x` comes before `y` or with it.
    fn le x y -> r : x~a, y~a, r~Bool
    # Coming before is transitive.
    lemma trans x y z : x~a, y~a, z~a, le x y, le y z
        ensures le x z
    # Any two values are in order one way or the other.
    lemma total x y : x~a, y~a
        ensures le x y or le y x
    # Two values each before the other are equal.
    lemma antisym x y : x~a, y~a, le x y, le y x
        ensures x == y

# Every value comes with itself.
export lemma refl x : Ord a, x~a
    ensures le x x
    proof
        have total x x

# Numbers, by size; this is also the order of `Nat`, `Char` and the
# fixed-width numbers.
instance Ord Int
    transparent fn le x y
        x <= y

# `False` before `True`.
instance Ord Bool
    transparent fn le x y
        not x or y

# Strings by their characters' scalar values, which is the order of their
# UTF-8 bytes.
instance Ord String
    transparent fn le x y
        string_le x y
    lemma trans x y z
        proof
            __builtin
    lemma total x y
        proof
            __builtin
    lemma antisym x y
        proof
            __builtin

# Lists by their first elements where they differ; a list before any longer
# one that starts with it.
instance Ord (List a) : Ord a
    transparent fn le xs ys
        match xs
            []      -> True
            x :: xr ->
                match ys
                    []      -> False
                    y :: yr -> Ord.le x y and (not (Ord.le y x) or le xr yr)
    lemma trans xs ys zs
        proof
            match xs
                []      -> auto
                x :: xr ->
                    match ys
                        []      -> auto
                        y :: yr ->
                            match zs
                                []      -> auto
                                z :: zr ->
                                    have Ord.trans x y z
                                    if Ord.le z x
                                        have Ord.trans y z x
                                        have Ord.trans z x y
                                        have trans xr yr zr
                                    else
                                        auto
    lemma total xs ys
        proof
            match xs
                []      -> auto
                x :: xr ->
                    match ys
                        []      -> auto
                        y :: yr ->
                            have Ord.total x y
                            have total xr yr
    lemma antisym xs ys
        proof
            match xs
                []      -> auto
                x :: xr ->
                    match ys
                        []      -> auto
                        y :: yr ->
                            have Ord.antisym x y
                            have antisym xr yr

# `None` before every `Some`, which are ordered by what they hold.
instance Ord (Option a) : Ord a
    transparent fn le p q
        match p
            None   -> True
            Some x ->
                match q
                    None   -> False
                    Some y -> Ord.le x y
    lemma trans p q r
        proof
            match p
                None   -> auto
                Some x ->
                    match q
                        None   -> auto
                        Some y ->
                            match r
                                None   -> auto
                                Some z -> have Ord.trans x y z
    lemma total p q
        proof
            match p
                None   -> auto
                Some x ->
                    match q
                        None   -> auto
                        Some y -> have Ord.total x y
    lemma antisym p q
        proof
            match p
                None   -> auto
                Some x ->
                    match q
                        None   -> auto
                        Some y -> have Ord.antisym x y

# Arrays by their first elements where they differ; an array before any
# longer one that starts with it. `Bytes` are ordered by byte.
instance Ord (Array a) : Ord a
    transparent fn le xs ys
        array_le_from xs ys (array_mismatch xs ys)
    lemma trans xs ys zs
        proof
            have array_le_skip xs ys 0
            have array_le_skip ys zs 0
            have array_le_skip xs zs 0
            have array_le_trans xs ys zs 0
    lemma total xs ys
        proof
            have array_le_skip xs ys 0
            have array_le_skip ys xs 0
            have array_le_total xs ys 0
    lemma antisym xs ys
        proof
            have array_le_skip xs ys 0
            have array_le_skip ys xs 0
            have array_le_len xs ys 0
            have array_le_same xs ys 0

# Whether `xs` comes before `ys` or with it, comparing from index `i` on.
fn array_le_from xs ys i -> r : Ord a, xs~Array a, ys~Array a, i~Nat, i <= len xs, r~Bool
    decreasing len xs - i
    if len xs <= i
        True
    else if len ys <= i
        False
    else
        Ord.le xs[i] ys[i] and (not (Ord.le ys[i] xs[i]) or array_le_from xs ys (i + 1))

# The first index where two arrays differ, or the shorter one's length.
fn array_mismatch xs ys -> i : Eq a, xs~Array a, ys~Array a, i~Nat, i <= len xs, i <= len ys,
                               (i < len xs and i < len ys) implies not (xs[i] == ys[i])
    array_mismatch_from xs ys 0

# `array_mismatch`, looking from index `i` on.
fn array_mismatch_from xs ys i -> r : Eq a, xs~Array a, ys~Array a, i~Nat, i <= len xs, i <= len ys,
                                      r~Nat, i <= r, r <= len xs, r <= len ys,
                                      (r < len xs and r < len ys) implies not (xs[r] == ys[r])
    decreasing len xs - i
    if i < len xs and i < len ys and xs[i] == ys[i]
        array_mismatch_from xs ys (i + 1)
    else
        i

# Before the first index where they differ, two arrays are equal.
lemma array_mismatch_same xs ys k : xs~Array a, ys~Array a, k~Nat, k < array_mismatch xs ys
    ensures xs[k] == ys[k]
    proof
        have array_mismatch_from_same xs ys 0 k

lemma array_mismatch_from_same xs ys i k : xs~Array a, ys~Array a, i~Nat, i <= len xs,
                                           i <= len ys, k~Nat, i <= k,
                                           k < array_mismatch_from xs ys i
    ensures xs[k] == ys[k]
    proof
        decreasing len xs - i
        if i < len xs and i < len ys and xs[i] == ys[i] and i < k
            have array_mismatch_from_same xs ys (i + 1) k
        else
            auto

# Elements that are equal don't decide the order: comparing from `i` is
# comparing from where the arrays first differ.
lemma array_le_skip xs ys i : Ord a, xs~Array a, ys~Array a, i~Nat, i <= array_mismatch xs ys
    ensures array_le_from xs ys i == array_le_from xs ys (array_mismatch xs ys)
    proof
        decreasing array_mismatch xs ys - i
        if i == array_mismatch xs ys
            auto
        else
            have array_mismatch_same xs ys i
            have refl xs[i]
            have array_le_skip xs ys (i + 1)

lemma array_le_trans xs ys zs i : Ord a, xs~Array a, ys~Array a, zs~Array a, i~Nat,
                                  i <= len xs, i <= len ys, array_le_from xs ys i, array_le_from ys zs i
    ensures array_le_from xs zs i
    proof
        decreasing len xs - i
        if len xs <= i or len ys <= i or len zs <= i
            auto
        else
            have Ord.trans xs[i] ys[i] zs[i]
            if Ord.le zs[i] xs[i]
                have Ord.trans ys[i] zs[i] xs[i]
                have Ord.trans zs[i] xs[i] ys[i]
                have array_le_trans xs ys zs (i + 1)
            else
                auto

lemma array_le_total xs ys i : Ord a, xs~Array a, ys~Array a, i~Nat, i <= len xs,
                               i <= len ys
    ensures array_le_from xs ys i or array_le_from ys xs i
    proof
        decreasing len xs - i
        if len xs <= i or len ys <= i
            auto
        else
            have Ord.total xs[i] ys[i]
            have array_le_total xs ys (i + 1)

lemma array_le_len xs ys i : Ord a, xs~Array a, ys~Array a, i~Nat, i <= len xs, i <= len ys,
                             array_le_from xs ys i, array_le_from ys xs i
    ensures len xs == len ys
    proof
        decreasing len xs - i
        if len xs <= i or len ys <= i
            auto
        else
            have Ord.antisym xs[i] ys[i]
            have array_le_len xs ys (i + 1)

lemma array_le_same xs ys i : Ord a, xs~Array a, ys~Array a, i~Nat, i <= len xs, i <= len ys,
                              array_le_from xs ys i, array_le_from ys xs i
    ensures forall k : k~Nat, i <= k, k < len xs, xs[k] == ys[k]
    proof
        decreasing len xs - i
        if len xs <= i or len ys <= i
            auto
        else
            have Ord.antisym xs[i] ys[i]
            if k == i
                auto
            else
                have array_le_same xs ys (i + 1) k

# ── Operators (M24) ──────────────────────────────────────────────────────────
# On numbers, `+ - *`, negation and comparisons are built in. On another
# type they are its instance's: `x + y` is `add x y`, `-x` is `neg x`, and
# `x <= y` is `le x y` (`x < y` is `not (le y x)`).

# Values with `+`.
export class Add a
    fn add x y -> r : x~a, y~a, r~a

# Values with `-`.
export class Sub a
    fn sub x y -> r : x~a, y~a, r~a

# Values with `*`.
export class Mul a
    fn mul x y -> r : x~a, y~a, r~a

# Values with negation, `-x`.
export class Neg a
    fn neg x -> r : x~a, r~a

# Values with an associative `+` and a `zero` it leaves alone.
export class Monoid a
    fn zero -> r : r~a
    # Adding three values doesn't depend on which two come first.
    lemma assoc x y z : Add a, x~a, y~a, z~a
        ensures (x + y) + z == x + (y + z)
    # `zero` on the left changes nothing.
    lemma zero_add x : Add a, x~a
        ensures zero + x == x
    # `zero` on the right changes nothing.
    lemma add_zero x : Add a, x~a
        ensures x + zero == x

instance Add Int
    transparent fn add x y
        x + y

instance Sub Int
    transparent fn sub x y
        x - y

instance Mul Int
    transparent fn mul x y
        x * y

instance Neg Int
    transparent fn neg x
        0 - x

instance Monoid Int
    transparent fn zero
        0

# ── Functors (M25) ───────────────────────────────────────────────────────────

# A container whose elements a function can be applied to, keeping its
# shape: `List`, `Option`, and `Array` (in `std.array`).
export class Functor f
    # `g` applied to each element.
    fn fmap g xs -> ys : g~(a -> b), xs~f a, ys~f b
    # Applying the identity changes nothing.
    lemma fmap_id xs : xs~f a
        ensures fmap (\x -> x) xs == xs
    # Applying `h` then `g` is applying both at once.
    lemma fmap_comp g h xs : g~(b -> c), h~(a -> b), xs~f a
        ensures fmap (\x -> g (h x)) xs == fmap g (fmap h xs)

instance Functor List
    transparent fn fmap g xs
        match xs
            []        -> []
            x :: rest -> g x :: fmap g rest
    lemma fmap_id xs
        proof
            match xs
                []        -> auto
                _ :: rest -> have fmap_id rest
    lemma fmap_comp g h xs
        proof
            match xs
                []        -> auto
                _ :: rest -> have fmap_comp g h rest

instance Functor Option
    transparent fn fmap g o
        match o
            None   -> None
            Some x -> Some (g x)

# `g` applied to the value; an error stays as it is.
instance Functor (Result e)
    transparent fn fmap g r
        match r
            Ok x  -> Ok (g x)
            Err e -> Err e

# ── Sizes ────────────────────────────────────────────────────────────────────

# How much a value of type `a` holds: what `size` gives. Sizes of values of
# the same type compare (`<`, `<=`, `==`), and that is all they do.
export abstract enum Size +a : a~Type

# Sizes in their order: what `list.sort` and `math.min` take them by.
instance Ord (Size a)
    transparent fn le x y
        x <= y

# How much `x` holds: a list's, an array's or a string's elements, as `len`
# counts them; a number's distance from zero. What a recursive call on a
# part of `x`, or on the rest `uncons` leaves, has less of.
export fn size x -> r : x~a, r~Size a
    __builtin

# ── Sequences ────────────────────────────────────────────────────────────────
# On a type with a `Seq` instance other than `List`, `[]` in a `match` means
# `uncons` gave `None`, and `x :: rest` that it gave `Some (x, rest)`.

# A sequence that can be taken apart from the front: `[]`, `x :: rest` and
# `[p1, …, pn]` in a `match` on one.
export class Seq s
    # The elements' type.
    type Elem
    # The pieces `split_at` cuts: a `View` of the sequence, unless an
    # instance cuts pieces of a type of its own.
    type Piece = View s : Seq Piece, Seq.Elem Piece == Elem
    # The first element and the rest, which is smaller (its `size`, what
    # recursion on the rest makes smaller); `None` only when there are none.
    fn uncons xs -> r : xs~s, r~Option (Elem, s),
                        match r
                            None           -> True
                            Some (_, rest) -> size rest < size xs
    # How many elements: as many as `uncons` takes off.
    transparent fn len xs -> n : xs~s, n~Nat
        match xs
            []        -> 0
            _ :: rest -> 1 + Seq.len rest
    # `len` counts what `uncons` takes off.
    lemma len_uncons xs : xs~s
        ensures Seq.len xs == match uncons xs
            None           -> 0
            Some (_, rest) -> 1 + Seq.len rest
    # Whether `xs` has at least `n` elements, walking at most `n` of them.
    fn at_least n xs -> r : n~Nat, xs~s, r~Bool, r == (Seq.len xs >= n)
        have len_uncons xs
        if n == 0
            True
        else
            match xs
                []        -> False
                _ :: rest -> at_least (n - 1) rest
    # The first `n` elements, a piece of `n`, and the rest after them, the
    # other `Seq.len xs - n`, in time proportional to `n`.
    fn split_at n xs -> r : n~Nat, xs~s, n <= Seq.len xs, r~(Piece, s),
                            match r
                                (piece, rest) -> size rest <= size xs and Seq.len rest + n == Seq.len xs and Seq.len piece == n
        have len_uncons xs
        if n == 0
            (View xs 0, xs)
        else
            match xs
                []        -> (View xs 0, xs)
                _ :: rest ->
                    let (_, back) = split_at (n - 1) rest
                    (View xs n, back)
    # Whether `x` is one of the elements: by default, looked for from the
    # first, as `uncons` takes them off.
    transparent fn contains xs x -> r : Eq Elem, xs~s, x~Elem, r~Bool
        match xs
            []        -> False
            y :: rest -> y == x or contains rest x
    # `contains` looks among what `uncons` takes off.
    lemma contains_uncons xs x : Eq Elem, xs~s, x~Elem
        ensures contains xs x == match uncons xs
            None           -> False
            Some (y, rest) -> y == x or contains rest x
    # How many elements equal `x`: at most all of them. By default, counted
    # from the first, as `uncons` takes them off.
    transparent fn count x xs -> n : Eq Elem, x~Elem, xs~s, n~Nat, n <= Seq.len xs
        have len_uncons xs
        match xs
            []        -> 0
            y :: rest -> (if y == x then 1 else 0) + count x rest
    # `count` counts among what `uncons` takes off.
    lemma count_uncons x xs : Eq Elem, x~Elem, xs~s
        ensures count x xs == match uncons xs
            None           -> 0
            Some (y, rest) -> (if y == x then 1 else 0) + count x rest

# A list's `match` is built in; this instance is for generic code.
# Its pieces are lists: a prefix's cells are reused where the list isn't
# shared, and copied where it is.
instance Seq (List a)
    type Elem = a
    type Piece = List a
    transparent fn uncons xs
        match xs
            []        -> None
            x :: rest -> Some (x, rest)
    transparent fn split_at n xs
        let rest = list_drop n xs
        (list_take n xs, rest)

# The rest is a slice of the array: constant time; so is its length. So
# are its pieces.
instance Seq (Array a)
    type Elem = a
    type Piece = Array a
    transparent fn uncons xs
        if builtin_len xs == 0 then None else Some (xs[0], array_rest xs)
    transparent fn len xs
        builtin_len xs
    transparent fn at_least n xs
        builtin_len xs >= n
    transparent fn split_at n xs
        (array_slice xs 0 n, array_slice xs n (builtin_len xs))
    # By index, from the first element.
    transparent fn contains xs x
        array_contains_from xs x 0
    lemma contains_uncons xs x
        proof
            if builtin_len xs == 0 then auto else have array_contains_rest xs x 0
    # By index, from the first element.
    transparent fn count x xs
        array_count_from x xs 0
    lemma count_uncons x xs
        proof
            if builtin_len xs == 0 then auto else have array_count_rest x xs 0

# By characters. Its pieces are strings sharing its bytes.
instance Seq String
    type Elem = Char
    type Piece = String
    transparent fn uncons s
        if builtin_len s.bytes == 0 then None else Some (string_first s, string_rest s)
    transparent fn len s
        builtin_len s
    lemma len_uncons s
        proof
            if builtin_len s.bytes == 0
                auto
            else
                have len (string_rest s) + 1 == builtin_len s
    # The class's promises, and that the pieces' bytes are the string's:
    # proved here once, so a caller has it rather than proving it again
    # from the slices `string_prefix` and `string_drop` promise.
    transparent fn split_at n s -> r : n~Nat, s~String, n <= builtin_len s, r~(String, String),
                                       match r
                                           (piece, rest) -> size rest <= size s and builtin_len rest + n == builtin_len s and builtin_len piece == n
                                                            and piece.bytes ++ rest.bytes == s.bytes
        let rest = string_drop n s
        let k = builtin_len s.bytes - builtin_len rest.bytes
        # Its bytes and the rest's are the string's, so their characters are.
        have (string_prefix s k).bytes ++ rest.bytes == s.bytes
        (string_prefix s k, rest)

# The first `count` elements of `from`, sharing its storage: the pieces
# `split` cuts from a sequence whose instance cuts none of its own type.
export record View s
    from~s
    count~Nat

# Its size is its sequence's and its count's, as a record's: `uncons`
# makes both smaller. Its pieces are views of the same sequence.
instance Seq (View s) : Seq s
    type Elem = Seq.Elem s
    type Piece = View s
    transparent fn uncons v
        if v.count == 0
            None
        else
            match Seq.uncons v.from
                None           -> None
                Some (x, rest) -> Some (x, View rest (v.count - 1))
    # The smaller of its count and its sequence's length.
    transparent fn len v
        let n = Seq.len v.from
        if v.count <= n then v.count else n
    lemma len_uncons v
        proof
            have Seq.len_uncons v.from
    transparent fn at_least n v
        if n <= v.count then Seq.at_least n v.from else False
    transparent fn split_at n v
        (View v.from n, View (seq_drop n v.from) (v.count - n))

# The first `n` elements of `xs`, as a `Seq.Piece`: `split_at`'s piece,
# of `n` elements.
export fn take n xs -> r : Seq s, n~Nat, xs~s, n <= Seq.len xs, r~Seq.Piece s, Seq.len r == n
    let (front, _) = split_at n xs
    front

# What is left of `xs` after its first `n` elements: `split_at`'s rest.
export fn drop n xs -> r : Seq s, n~Nat, xs~s, n <= Seq.len xs, r~s, size r <= size xs, Seq.len r + n == Seq.len xs
    let (_, rest) = split_at n xs
    rest

# The longest prefix of `xs` whose elements satisfy `p`, and the rest after
# it: counted with `uncons`, then cut with `split_at`.
export fn split_while p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~(Seq.Piece s, s),
                                  match r
                                      (_, rest) -> size rest <= size xs
    split_at (count_while p xs 0) xs

# The longest prefix of `xs` whose elements satisfy `p`: `split_while`'s
# piece.
export fn take_while p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~Seq.Piece s
    let (front, _) = split_while p xs
    front

# What is left of `xs` after the elements at its front satisfying `p`:
# `split_while`'s rest.
export fn drop_while p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~s, size r <= size xs
    let (_, rest) = split_while p xs
    rest

# The elements of `xs` before the first that satisfies `p`, all of them if
# none does, and the rest, from that element on: `split_while` of `p`'s
# negation. Whether the rest is empty tells whether one does.
export fn split_until p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~(Seq.Piece s, s),
                                  match r
                                      (_, rest) -> size rest <= size xs
    split_while (\x -> not (p x)) xs

# The elements of `xs` before the first that satisfies `p`, all of them if
# none does: `split_until`'s piece.
export fn take_until p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~Seq.Piece s
    take_while (\x -> not (p x)) xs

# What is left of `xs` from the first element that satisfies `p` on, empty
# if none does: `split_until`'s rest.
export fn drop_until p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~s, size r <= size xs
    drop_while (\x -> not (p x)) xs

# The pieces of `xs` between the elements satisfying `p`, which are
# dropped: `k` of them give `k + 1` pieces, empty ones included.
export fn split p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~List (Seq.Piece s)
    decreasing size xs
    let (piece, rest) = split_while (\x -> not (p x)) xs
    match rest
        []        -> [piece]
        _ :: more -> piece :: split p more

# Whether `p` holds for every element of `xs`: `True` when it has none.
export transparent fn all p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~Bool
    match xs
        []        -> True
        x :: rest -> p x and all p rest

# Whether `p` holds for some element of `xs`: `False` when it has none.
export transparent fn any p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~Bool
    match xs
        []        -> False
        x :: rest -> p x or any p rest

# What holds for every element holds for each one.
export lemma all_contains p xs x : Seq s, Eq (Seq.Elem s), p~(Seq.Elem s -> Bool), xs~s, x~Seq.Elem s,
                                   all p xs, contains xs x
    ensures p x
    proof
        decreasing size xs
        have contains_uncons xs x
        match xs
            y :: rest -> if y == x then auto else have all_contains p rest x
            []        -> auto

# What holds for one element holds for some.
export lemma any_contains p xs x : Seq s, Eq (Seq.Elem s), p~(Seq.Elem s -> Bool), xs~s, x~Seq.Elem s,
                                   contains xs x, p x
    ensures any p xs
    proof
        decreasing size xs
        have contains_uncons xs x
        match xs
            y :: rest -> if y == x then auto else have any_contains p rest x
            []        -> auto

# How many elements at the front of `xs` satisfy `p`, after `n`: at most
# all of them.
fn count_while p xs n -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, n~Nat, r~Nat, r <= n + Seq.len xs
    have Seq.len_uncons xs
    match xs
        []        -> n
        x :: rest -> if p x then count_while p rest (n + 1) else n

# The first `n` elements of `xs` (all of them if it is shorter): its cells,
# reused where it isn't shared.
fn list_take n xs -> r : n~Nat, xs~List a, n <= Seq.len xs, r~List a, Seq.len r == n
    match xs
        []        -> []
        x :: rest -> if n == 0 then [] else x :: list_take (n - 1) rest

# What is left of `xs` after its first `n` elements.
fn list_drop n xs -> r : n~Nat, xs~List a, n <= Seq.len xs, r~List a, size r <= size xs, Seq.len r + n == Seq.len xs
    match xs
        []        -> xs
        _ :: rest -> if n == 0 then xs else list_drop (n - 1) rest

# What is left of `s` after its first `n` characters.
fn string_drop n s -> r : n~Nat, s~String, n <= len s, r~String, len r.bytes <= len s.bytes, len r + n == len s,
                          r.bytes == array_slice s.bytes (len s.bytes - len r.bytes) (len s.bytes)
    decreasing len s.bytes
    if n == 0 or len s.bytes == 0
        s
    else
        let t = string_rest s
        let r = string_drop (n - 1) t
        # What is left of what is left of `s` is what is left of `s`.
        have array_slice t.bytes (len t.bytes - len r.bytes) (len t.bytes) == array_slice s.bytes (len s.bytes - len r.bytes) (len s.bytes)
        r

# What is left of `xs` after its first `n` elements (`Seq (View s)`'s
# `split_at`).
fn seq_drop n xs -> r : Seq s, n~Nat, xs~s, n <= Seq.len xs, r~s, size r <= size xs, Seq.len r + n == Seq.len xs
    have Seq.len_uncons xs
    if n == 0
        xs
    else
        match xs
            []        -> xs
            _ :: rest -> seq_drop (n - 1) rest

# All but the first element: a slice sharing the array's storage.
fn array_rest xs -> r : xs~Array a, len xs > 0, r~Array a, len r + 1 == len xs, r == array_slice xs 1 (len xs)
    __builtin

# Whether `x` is among the elements of `xs` from index `i` on.
fn array_contains_from xs x i -> r : Eq a, xs~Array a, x~a, i~Nat, i <= builtin_len xs, r~Bool
    decreasing builtin_len xs - i
    if i < builtin_len xs then xs[i] == x or array_contains_from xs x (i + 1) else False

# How many elements of `xs` from index `i` on equal `x`: at most those.
fn array_count_from x xs i -> n : Eq a, x~a, xs~Array a, i~Nat, i <= builtin_len xs, n~Nat, n + i <= builtin_len xs
    decreasing builtin_len xs - i
    if i < builtin_len xs then (if xs[i] == x then 1 else 0) + array_count_from x xs (i + 1) else 0

# Looking in `xs` from `i + 1` on is looking in its rest from `i` on.
lemma array_contains_rest xs x i : Eq a, xs~Array a, x~a, i~Nat, i < builtin_len xs
    ensures array_contains_from xs x (i + 1) == array_contains_from (array_rest xs) x i
    proof
        decreasing builtin_len xs - i
        if i + 1 < builtin_len xs then have array_contains_rest xs x (i + 1) else auto

# Counting in `xs` from `i + 1` on is counting in its rest from `i` on.
lemma array_count_rest x xs i : Eq a, x~a, xs~Array a, i~Nat, i < builtin_len xs
    ensures array_count_from x xs (i + 1) == array_count_from x (array_rest xs) i
    proof
        decreasing builtin_len xs - i
        if i + 1 < builtin_len xs then have array_count_rest x xs (i + 1) else auto

# Elements `i` to `j` of `xs`, not `j`: a slice sharing its storage.
fn array_slice xs i j -> r : xs~Array a, i~Nat, j~Nat, i <= j, j <= builtin_len xs, r~Array a, builtin_len r == j - i
    __builtin

# The first `k` bytes of `s`, sharing them: a run-time error unless a
# character starts at `k` (or `k` is the end).
fn string_prefix s k -> r : s~String, k~Nat, k <= len s.bytes, r~String, len r.bytes == k,
                            r.bytes == array_slice s.bytes 0 k
    __builtin

# A non-empty string's first character.
fn string_first s -> c : s~String, len s.bytes > 0, c~Char
    __builtin

# All but a non-empty string's first character: a slice sharing its bytes.
fn string_rest s -> r : s~String, len s.bytes > 0, r~String,
                        len r.bytes < len s.bytes, len r + 1 == len s,
                        r.bytes == array_slice s.bytes (len s.bytes - len r.bytes) (len s.bytes)
    __builtin

check string_first "€x" == c'€'
check string_rest "€x" == "x"
check string_first "a" == c'a'
check string_rest "a" == ""
check uncons "" == None
check uncons "€x" == Some (c'€', "x")
check array_rest b"abc" == b"bc"
check array_slice b"abc" 1 2 == b"b"
check string_prefix "€x" 3 == "€"

# Whether `x` comes before `y` by their bytes (`Ord String`).
fn string_le x y -> r : x~String, y~String, r~Bool
    __builtin

# `x`, as a value of type `t`: `the (Option Int) None` is `None` at
# `Option Int`. It says the type of a value whose type nothing else tells.
export transparent fn the t x -> r : t~ghost Type, x~t, r~t, r == x
    x
