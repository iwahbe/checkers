# Types and constraints

Checkers is dependently typed: a type can mention values (`Vec a n`, a list of length `n`), a type can carry a condition its values satisfy (`n~Nat, n < 256`), and the compiler proves each condition where a value must meet one. Types are written in one place only, constraint lists, and most of what a program says about its values is a constraint.

## Constraint lists

```text
constraints ::= constraint { ',' constraint }
constraint  ::= lname '~' [ 'ghost' | 'own' ] type
              | lname ':' expr
              | expr
```

A constraint list follows `:` in a function's or lemma's signature, a constructor, a class's or instance's header, and makes up a record field's line and a type alias. Each constraint is one of:

| Constraint | Meaning |
|---|---|
| `x~T` | `x` has type `T` |
| `x~ghost T` | `x` exists only in specifications, and is erased ([ghost](#ghost)) |
| `x~own T` | `x` is used exactly once ([own](#own)) |
| a `Bool` expression | a predicate: a precondition, postcondition or invariant |
| `name: e` | a named predicate, used by name ([Proofs](proofs.md#forall)) |
| `C t` | a class constraint ([Classes](classes.md)) |

A name may be given several typings, and they combine: `x~Int, x~Nat` is an `Int` that is also a `Nat`, as `x~Int, x >= 0` is. Each typing's refinement is checked as the first's is, in any order. They must share a base type (E0372 for `x~Int, x~Bool`), and a refinement inside a type doesn't combine: `xs~List Int, xs~List Nat` is E0372 too.

```checkers
fn positive x -> r : x~Int, x~(n~Int, n > 0), r~Int, r~Nat
    x
```

```checkers,compile_fail,E0372
fn both x : x~Int, x~Bool
    x
```

In a function's signature, a predicate that mentions only parameters is a **precondition**; one that mentions the result is a **postcondition**. Each predicate may rely on those before it: a call in a later predicate must meet its callee's preconditions given the earlier ones.

```checkers
fn clamp lo hi x -> r : lo~Int, hi~Int, lo <= hi, x~Int,
                        r~Int, lo <= r, r <= hi
    if x < lo then lo else if x > hi then hi else x
```

### Two namespaces

After `~`, a `Uname` names a type; anywhere else it names a constructor or a constant. So a type and a constructor may share a name (a record's constructor always does), and `enum Json` may have a constructor `Bool b : b~Bool`. Lowercase names have one namespace, shared by values and types, which is what lets a type mention a value (`p~Parsed Json src i`).

## Built-in types

These are in the prelude, available in every module.

| Type | Values |
|---|---|
| `Bool` | `True`, `False` |
| `Unit` | `()`, the one value; the result of a function with no result to give |
| `Int` | integers of any size |
| `Nat` | `n~Int, n >= 0` |
| `U8`, `U16`, `U32`, `U64` | `Nat`s below 2^8, 2^16, 2^32 and 2^64 |
| `I8`, `I32`, `I64` | `Int`s from -2^(k-1) to 2^(k-1) - 1, for k = 8, 32, 64 |
| `Char` | a Unicode scalar value: a `Nat` up to 0x10FFFF, not a surrogate |
| `String` | text: a sequence of bytes that is valid UTF-8 |
| `Array a` | a sequence of `a`s, indexed from 0 |
| `Bytes` | `Array U8` |
| `List a` | `[]`, or `x :: rest` |
| `Option a` | `None`, or `Some x` |
| `Result e a` | `Ok x`, or `Err e` |
| `(a, b, …)` | tuples of two or more values |
| `a -> b` | functions ([Function types](#function-types)) |
| `Type` | types themselves |

All values are immutable. `Ord` and `Functor`, the prelude's classes, are in [Classes](classes.md#the-prelude-s-classes).

### Numbers

`Int` and `Nat` have no fixed size: arithmetic never overflows and never wraps. The fixed-width types are not separate number systems but refinements of `Int` (and of `Nat`, the unsigned ones), so they mix freely with each other and with `Int`; staying in range is something the compiler proves, not something that is checked at run time or that wraps.

```checkers
fn next b -> n : b~U8, n~Nat
    b + 1

fn byte n -> b : n~Nat, n < 256, b~U8
    n

lemma next_past_byte
    ensures next 255 == 256
```

**Arithmetic.** `+ - * / %` take two numbers. The result of `+`, `*`, `/` and `%` on `Nat`s is a `Nat`; on anything else, an `Int`. `a - b` on `Nat`s is a `Nat` too, and needs `a >= b` to be proven (an obligation); on `Int`s it needs nothing. Division and remainder are Euclidean: the remainder is never negative (`-7 / 2 == -4`, `-7 % 2 == 1`), and the divisor must be proven non-zero.

```checkers,compile_fail,E0450
fn under a b -> c : a~Nat, b~Nat, c~Nat
    a - b
```

**Signed differences.** The operands of `a - b` select the subtraction, and a type stated later doesn't change it: after `let d = a - b`, `have d~Int` doesn't remove the obligation. To get a difference that may be negative from two `Nat`s, write `a + (-b)`. `-b` is an `Int`, so the sum is an `Int`, with no obligation.

```checkers
fn offset a b -> d : a~Nat, b~Nat, d~Int
    let d = a + (-b)
    d

lemma offset_negative
    ensures offset 1 3 == -2
lemma offset_positive
    ensures offset 3 1 == 2
```

**Ranges.** Where each operand's bounds are constants, from a literal or from a type such as `U8`, the result keeps them: for a `U8` `x`, `x + 1` has type `(n~Nat, 1 <= n, n <= 256)`. Multiplication takes the extreme products, `%` by a constant `c` gives `0` to `c - 1`, and a bound that isn't a constant is dropped. The branches of an `if` whose type is inferred get the smallest range holding both. Ranges are what let `x % 16` be stored in a byte ([Arrays](#arrays)).

**Literals** take their type from where they are used, and are `Nat` when nothing decides. A number literal where something other than a number is expected is a type error.

### Text

A `String` is UTF-8 text; it can't hold invalid UTF-8. It is a record of its bytes, `bytes~Bytes, valid_utf8 bytes`, and is stored as them, so `s.bytes` (or `string.bytes s`) costs nothing. `len s` is its number of **characters**, which takes time linear in its length to count, and `len s.bytes` its number of bytes, at once. Building a string from bytes needs them proven UTF-8: `String b` where `valid_utf8 b` is known, or `string.from_utf8 b`, which checks. The prover sees a string as its characters, and knows every string's bytes are UTF-8. A `Char` is one Unicode scalar value, written `c'é'`; a byte literal `'a'` is a `U8`. Joining strings is `++`.

```checkers
lemma len_counts_chars
    ensures len "é" == 1
lemma bytes_len_counts_bytes
    ensures len "é".bytes == 2
lemma strings_append
    ensures "ab" ++ "c" == "abc"
lemma bytes_are_utf8
    ensures "é".bytes == b"\xC3\xA9"

fn checked b -> r : b~Bytes, r~Option String
    if valid_utf8 b then Some (String b) else None
```

### Arrays

`Array a` is an immutable sequence with constant-time length and indexing. `len a` is its length; `a[i]` is its element `i` and needs `i < len a` proven (indices are `Nat`s, so `i >= 0` is given). `a ++ b` joins two arrays. `std.collection.array` builds and transforms them (`from`, `init`, `map`, `set`, `slice`, …).

`Bytes` is `Array U8`, written `b"…"`. `[1, 2, 3]` is an array where one is expected. Arrays of fixed-width numbers (`U8`, `I32`, `U64`, …), of `Char`s and of `Bool`s are stored packed, one to eight bytes per element; any other element takes a machine word.

```checkers
import std.collection.array

fn last xs -> x : xs~Array Int, len xs > 0, x~Int
    xs[len xs - 1]

lemma last_of_array
    ensures last [1, 2, 3] == 3
lemma byte_index_is_char
    ensures b"hi"[0] == 'h'
```

### Lists

`List a` is a linked list: `[]` is the empty list, `x :: rest` a list starting with `x`, and `[1, 2, 3]` is `1 :: 2 :: 3 :: []`. `len xs` and `xs ++ ys` work on lists too. Lists are taken apart with `match`; `std.collection.list` has the usual functions with their proofs.

### `Option` and `Result`

`Option a` is `None` or `Some x`; `Result e a` is `Ok x` or `Err e`. Both are monads, whose computations a `do` block joins ([Expressions](expressions.md#do-blocks)), and `Functor`s, whose `fmap` maps the value. They are ordinary enums of the prelude.

### Tuples

`(a, b)` is a pair, `(a, b, c)` a triple, and so on; `()` is `Unit`. A tuple is taken apart with a pattern: `let (x, y) = p`. There is no one-element tuple: `(e)` is just `e`.

A tuple of more than two is a pair whose second part is the rest: `(a, b, c)` and `(a, (b, c))` are the same type, and `(1, (2, 3)) == (1, 2, 3)`. So a pattern may take a tuple apart into fewer parts, its last part the rest, and a function over `(a, t)` accepts a tuple of any length. Laid out in memory, a tuple is one block of its parts, however it was built.

```checkers
fn rest p -> r : p~(a, b, c), r~(b, c)
    let (_, more) = p
    more

lemma rest_of_triple
    ensures rest (1, 2, 3) == (2, 3)
lemma tuples_nest_right
    ensures (1, (2, 3)) == (1, 2, 3)
```

## Function types

`a -> b` is the type of functions from `a` to `b`. `->` associates to the right: `a -> b -> c` takes an `a` and gives a function from `b` to `c`, which is how every function of several parameters is typed. Inside a constraint list, a function type is written in parentheses: `f~(Int -> Bool)`.

A function type may name its parameter and result and constrain them, like a signature:

```text
'(' [ lname '~' ] type '->' [ lname '~' ] type { ',' expr } ')'
```

Predicates that mention only the parameter are preconditions; the others postconditions.

```checkers
type Big = n~Int, n >= 5

fn apply f x -> r : f~(x~Int -> y~Int, x >= 5, y >= 0), x~Big, r~Int, r >= 0
    f x

fn sub5 x -> y : x~Int, x >= 5, y~Int, y >= 0
    x - 5

lemma apply_named_function
    ensures apply sub5 7 == 2
lemma apply_lambda
    ensures apply (\x -> x - 5) 6 == 1
```

Calling such a function obliges its preconditions, and gives its postconditions as facts about the result. Passing a function where a refined function type is expected obliges two things, both proved by the compiler: the expected precondition implies the function's own, and the function's postcondition (given the expected precondition) implies the expected one.

**Later parameters.** A predicate in a parameter's type may mention any of the function's parameters, also those given after it. Only the predicates may: the rest of the type may mention only earlier parameters. At a call, the arguments it mentions are checked first, and then this one with their values put in.

```checkers
fn under f n -> r : f~(i~Int -> Int, i < n), n~Int, r~Int
    if 0 < n then f 0 else 0

fn small i -> r : i~Int, i < 3, r~Int
    i

lemma under_bounds_argument
    ensures under small 3 == 0
```

Here `under` may call `f` only below `n`, and so `small`, which needs an argument below 3, may be passed with `n` = 3. Applied to `f` alone, `under small` asks more: without `n`, `f` must accept every `Int`. `list.map`, `list.all` and `list.any` promise this way that they call their function only with elements of the list: `f~(x~a -> b, contains xs x)`.

**Partial application.** Applying a function to some of its arguments gives a function of the rest, whose preconditions and postconditions are the original's with the given arguments filled in. So `at_least 5`, for `fn at_least k x : x >= k, …`, can be passed wherever a function on numbers of at least 5 is expected.

## Refinements

A refinement is a type with a condition: `(n~Int, n >= 5)`, the `Int`s that are at least 5. It can be named with an alias (`type Big = n~Int, n >= 5`) or written in place, in parentheses; the two are the same type, and refinements are compared by what they imply, not by name.

**Gaining a refinement** is an obligation: a value checked against `Big` must be proven at least 5, where it is passed, returned or built. **Losing one** is free: a `Big` is an `Int`, and a `Nat` is an `Int`.

```checkers
type Small = n~Nat, n < 10

fn digit n -> d : n~Nat, d~Small
    n % 10

fn as_int d -> i : d~Small, i~Int
    d
```

### Refinements inside types

A refinement inside another type means the same thing: every element of a `List Small` is less than 10, and the prover assumes so. A value gains it where it is built: each element of a list literal, each `x` in `x :: rest`, the result of a lambda passed to `list.map`.

Losing it is free and **weakening** it is an obligation: a `List (n~Int, n >= 6)` may be used as a `List (n~Int, n >= 5)` once the compiler proves that `n >= 6` implies `n >= 5`. This follows **variance**: an `Option`, `List`, tuple, record or `Result` is covariant in each parameter used only in its fields, a function type is contravariant in its parameter and covariant in its result, and an abstract type is as its polarity marks say ([Modules](modules.md#abstract-types)).

An existing value gains a refinement inside its type only where every value of the type has it: a `List Int` can't be used as a `List Nat` (E0450), whatever is known of the elements of this list. Give the value the refined type where it is built.

```checkers,compile_fail,E0450
fn narrow xs -> ys : xs~List Int, ys~List Nat
    xs
```

## Type parameters

A lowercase name in a type that isn't in scope is a **type parameter**: an implicit argument of the function, filled in at each call from the arguments' types, and erased when the program runs.

```checkers
fn pair x y -> p : x~a, y~b, p~(a, b)
    (x, y)

lemma pair_mixes_types
    ensures pair 1 "one" == (1, "one")
```

A type parameter applied to arguments is a type constructor: in `xs~f Int`, `f` has kind `Type -> Type`, and may be `List`, `Option` or `Array`. Such parameters are usually constrained by a class ([Classes](classes.md#classes-over-type-constructors)).

**Marks in kinds.** A type constructor of kind `Type -> Type` may use its argument in any way: hold values of it, as `List` does, or take them, as `record Takes a` with a field `run~(a -> Nat)` does. A mark before the argument says which, as an abstract type's marks say of its parameters ([Modules](modules.md#abstract-types)):

- `+Type -> Type`: it only holds values of its argument, which is never to the left of a `->`. So with `f~(+Type -> Type)`, an `f Nat` is an `f Int`, and a recursive type may hold itself under `f`.
- `-Type -> Type`: it only takes values of its argument. An `f Int` is an `f Nat`.

```checkers
enum Free f a : f~(+Type -> Type), a~Type
    Done x    : x~a
    More rest : rest~f (Free f a)

fn widen t -> r : t~Free List Nat, r~Free List Int
    t
```

A type constructor given for one of these must keep the mark (E0382). One of a marked kind may be given where no mark is asked, not the other way round. A class clause says it too: `Functor`'s parameter is marked `+`, so in a function with the clause `Functor f`, `f` only holds values of its argument.

```checkers,compile_fail,E0382
record Holds f : f~(+Type -> Type)
    at~f Int

record Takes a
    run~(a -> Nat)

fn held x -> n : x~Holds Takes, n~Nat
    0
```

A name used as a module qualifier (`future` in `future.Future`) is never taken as a type parameter.

## Types that depend on values

A type may mention values: an enum's parameter can be a number (`Vec a n`), and a type can be computed by a function, evaluated while checking. In the standard library, the fields of a spawned process have types computed from how its streams were set up:

```checkers
enum Stream
    Pipe
    Inherit

fn handle s -> t : s~Stream, t~Type
    match s
        Pipe    -> Bytes
        Inherit -> Unit

fn example -> h : h~handle Pipe
    b"output"
```

When a `match` takes apart a variable, each arm is checked with the variable replaced by the arm's pattern in the expected type and in the types of the variables in scope ([Patterns](patterns.md#dependent-match)).

A type computed by a `match` on something unknown may be a resource if one of the `match`'s arms may be one. `proc.pipe_end s` is a `File` for `Pipe` and a `Unit` otherwise, so a value of it is used exactly once, except in an arm of `match s` that makes it a `Unit`.

## Types that hold types

A field may be a type, and other fields may use it:

```checkers
record Any
    t~Type
    x~t

let NUMBER = Any Int 3
let NESTED = Any Any NUMBER
```

A type that holds a type is larger than every type it can hold, so it can't hold itself: if it could, a value could be written of a type that has none, and proofs would mean nothing. Each use of such a type may be of a different size, which the compiler finds and never shows: in `Any Any NUMBER`, the `Any` it holds is a smaller one than it is itself. Where no sizes fit, it is E0236. Here `nest` takes and returns `Any`s of one size, but what it is given is larger each time around:

```checkers,compile_fail,E0236
record Any
    t~Type
    x~t

fn nest n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else nest (n - 1) (Any Any v)
```

A function whose result has no such type in it may call itself with larger types, as what it returns is the same whatever their size:

```checkers
record Any
    t~Type
    x~t

fn depth n v -> r : n~Int, n >= 0, v~Any, r~Int
    decreasing n
    if n == 0 then 0 else 1 + depth (n - 1) (Any Any v)
```

## Multiplicities

Every variable has a multiplicity: how many times it is used when the program runs.

### `ghost`

A `ghost` variable or field has multiplicity 0: it exists only in specifications. It may appear in types, predicates and proofs, never in code that runs (E0403), and it is erased. Ghost parameters are how a function talks about a value it doesn't need, such as the original list in a specification of an in-place step.

```checkers,compile_fail,E0403
fn bad g x -> y : g~ghost Nat, x~Nat, y~Nat
    g + x
```

Proofs are always ghost: a lemma, a `have`, and every predicate are erased.

### `own`

An `own` variable has multiplicity 1: it is used exactly once on every path. Values that hold resources (open files, child processes) are always used so, whether written `own` or not ([Actions and capabilities](effects.md#resources)). `own` is written on a parameter whose type is a type parameter, `v~own a`, so that a generic function may be given a resource: without it, the function might copy or drop its argument, so passing it a resource is an error. On a type that is a resource already it is redundant (W010); on one that can never be a resource it is an error (E0358). On a function type, `f~own (Unit -> a)`, it is the type `own (Unit -> a)` of a function called exactly once, so it may be given a closure that uses a resource ([One-shot closures and actions](effects.md#one-shot-closures-and-actions)); `own (…)` may be written on a function type anywhere a type is, as in `Option (own (Unit -> a))`. On an action's type it is the same: `act~own (Io a)` is an action run exactly once, so it may be given one that holds a resource, and `own (…)` may be written on an action type anywhere a type is too. On a function type's parameter, `(v~own a -> b)`, it says the function takes its argument once, so it may be given a function that takes a resource; a parameter whose type is a resource is taken once anyway. `ghost` can't be written inside a type, nor `own` there but on a function type, an action type or a function type's parameter (E0123).

`ghost` and `own` say how a function's parameter or a field is used, so they do nothing where nothing is used at run time, and are an error there (E0410): on a type's parameter (`record Error src : src~Bytes`, never `src~ghost Bytes`), which exists only in types; on a function's result, except `own` on a function or action type; on a lemma's parameter, except `ghost` on one that takes a type (`t~ghost Type`) and `own` on a function or action type; and on an alias's binder.

Every other variable has the default multiplicity: any number of times, including none.

## The prelude

The prelude is in scope in every module outside the standard library: the names `std.prelude` re-exports, from `std.core`, `std.seq`, `std.collection.list`, `std.collection.array`, `std.string` and `std.monad` ([Modules](modules.md)). Besides the types above, it has:

- the function `not` on `Bool`;
- the function `the t x`, which is `x` as a value of type `t`: it gives a value whose type nothing else tells its type, as `the (Option Int) None` does ([Classes](classes.md#classes-of-several-types));
- `len xs`, the number of elements of any sequence (the class `Seq`'s `len`): a `String`'s characters, an `Array`'s or a `List`'s elements, a set's; `contains xs x`, whether `x` is one of them, and `count xs x`, how many equal `x`; `all p xs` and `any p xs`, whether `p` holds for every element and for some ([Classes](classes.md#the-prelude-s-classes));
- the classes `Ord`, `Add`, `Sub`, `Mul`, `Neg`, `Monoid` and `Functor`, with their instances for its types ([Classes](classes.md#the-prelude-s-classes));
- the operators, whose meanings are in [Expressions](expressions.md#operators).
