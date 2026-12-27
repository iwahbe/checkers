# Recursion and termination

Every function must be shown to finish for every argument that meets its preconditions, unless it is declared `partial`. This is what makes a function's postcondition trustworthy (a function that never returned could promise anything), and what lets a recursive call assume the function's own postcondition: an induction on the recursion ([Proofs](proofs.md#induction)).

A function finishes if each recursive call (to itself, or to a function it calls that calls it back) is made on something smaller. There are three ways to show it.

## Structural recursion

A call is structurally smaller when an argument is a part of a parameter, taken out of it by a `match`: a list's tail, a tree's subtree. Nothing needs to be written.

```checkers
enum Tree
    Leaf
    Node left value right : left~Tree, value~Int, right~Tree

fn total t -> n : t~Tree, n~Int
    match t
        Leaf         -> 0
        Node l v r   -> total l + v + total r
```

Recursion through a container counts as structural when the function it goes through calls its function argument only with elements of the list. Each element of a list that is part of a parameter is itself a part of it, so a function on a tree whose children are in a `List` may pass itself to `list.map` with the children. The function passed may be the function's name, a partial application of it (`list.map (depth_from k) kids`: `kids`' elements are its next argument), or a lambda (`list.all (\k -> ok k) kids`: `k` is the part).

Where that function's body is visible, as it is for proofs (in the same module, or exported `transparent`), its body shows it: every use of its function parameter is a call on a part of the list, or passes the parameter on to a function that keeps the same promise.

```checkers
import std.collection.list

enum Rose
    Rose label kids : label~String, kids~List Rose

fn depth r -> n : r~Rose, n~Nat
    match r
        Rose _ kids -> 1 + list.max_of (list.map depth kids)

# `every` calls `p` only with elements of `xs`, as its body shows.
fn every xs p -> r : xs~List a, p~(a -> Bool), r~Bool
    match xs
        []        -> True
        x :: rest -> p x and every rest p

fn labelled r -> b : r~Rose, b~Bool
    match r
        Rose label kids -> label != "" and every kids labelled
```

A sealed function of another module makes the promise in its signature instead, so that changing its body never breaks an importer: its function parameter's precondition says the argument is in the container, as `list.all`'s `p~(x~a -> Bool, contains xs x)` does (`list.all` is exported `transparent`, and makes the promise anyway). Any membership works, `contains` or a container's own, as long as its body is visible (in the same module, or exported `transparent`) and shows it is true only of something equal to a part of the container. The function's body must keep the promise, which is proved like any precondition.

```checkers
import std.collection.list

export fn each xs p -> r : xs~List a, p~(x~a -> Bool, contains xs x), r~Bool
    match xs
        []        -> True
        x :: rest -> p x and each rest p
```

Without either, a call through it is E0301.

## `decreasing`

When the recursion isn't structural, the first line of the body may give a **measure**: `decreasing e`, where `e` is a `Nat` or a [size](#sizes), or a tuple of them compared lexicographically (first components first). At every recursive call, the measure at the call's arguments must be smaller than at the function's parameters, given the facts there. Each is an obligation, proved like any other.

```checkers
# The position of the first space at or after `i`.
fn find_space src i -> j : src~Bytes, i~Nat, i <= len src, j~Nat, j <= len src
    decreasing len src - i
    if i < len src and src[i] != ' ' then find_space src (i + 1) else i

fn ack m n -> r : m~Nat, n~Nat, r~Nat
    decreasing (m, n)
    if m == 0
        n + 1
    else if n == 0
        ack (m - 1) 1
    else
        ack (m - 1) (ack m (n - 1))
```

Functions that call each other share one measure: each gives its own `decreasing`, and every call between them must make the callee's measure, at the call's arguments, smaller than the caller's at its parameters.

Their measures needn't have the same number of parts. They are compared part by part from the first, and where the parts both have are equal, the one with fewer parts is the smaller. So a function with a helper that has more to count needs no part of its own for it:

```checkers
# How many cells a triangle of `n` rows has.
fn rows n -> r : n~Nat, r~Nat
    decreasing n
    if n == 0 then 0 else row (n - 1) n 0

# A row's cells counted one at a time, then the `n` rows after it.
fn row n width sum -> r : n~Nat, width~Nat, sum~Nat, r~Nat
    decreasing (n, width)
    if width > 0 then row n (width - 1) (sum + 1) else sum + rows n
```

`row` may call `rows n` with its own `n`, as `n` is less than `(n, width)` whatever `width` is. `rows` may call `row` only with a smaller `n`.

A `Nat` can't be compared with a [size](#sizes): each part is a size in all the measures that have it, or a number in all (E0304).

```checkers,compile_fail,E0304
fn down n xs -> r : n~Nat, xs~List Int, r~Nat
    decreasing n
    if n == 0 then 0 else along (n - 1) xs

fn along n xs -> r : n~Nat, xs~List Int, r~Nat
    decreasing size xs
    match xs
        []        -> 0
        _ :: rest -> down n rest
```

A recursive function used as a value inside its own recursion (passed to another function rather than called) can't be checked (E0303).

## Sizes

`size x` is how much `x` holds, however deep, for a value of any type. It counts **parts**: each element of a list or an array, each character of a string and each constructor that has fields (a record's, an enum's or a tuple's) is one, plus the parts it holds. A constructor without fields is none, and neither is a number. The value with fewer parts is smaller. Where two have as many, their numbers decide: the one whose numbers' distances from zero add up to less is smaller.

A size can only be compared, with `<`, `<=`, `==` and the others, and only with a size of a value of the same type; it never becomes a number. That makes it a measure for any type: anything inside a value is smaller than the value.

```checkers
enum Tree
    Leaf
    Node l v r : l~Tree, v~Int, r~Tree

fn depth t -> n : t~Tree, n~Nat
    decreasing size t
    match t
        Leaf       -> 0
        Node l _ r -> 1 + depth l + depth r

lemma size_counts_elements
    ensures size [5] < size [0, 0]
lemma size_counts_what_they_hold
    ensures size [[], []] < size [[1, 2, 3]]
lemma size_counts_chars
    ensures size "é" == size "a"
lemma size_counts_nodes
    ensures size (Node Leaf 100 Leaf) < size (Node Leaf 0 (Node Leaf 0 Leaf))
lemma size_ties_by_numbers
    ensures size [1, 2] < size [2, -2]
```

A list with fewer elements isn't always the smaller one, as its elements may hold more: a function that makes a list shorter while its elements grow is measured by `len`.

Code can call `size` too: it walks the value, by its type, and counts at run time. The size of an array whose elements hold no parts (`Bytes`, an array of numbers) takes constant time; its numbers are added up only if it is compared with a size of as many parts.

## Guessed measures

A function whose recursion isn't structural and that has no `decreasing` gets a measure guessed by the compiler, which checks it as if it had been written. The candidates are, for each parameter, its size (a number itself, the length of a list, array, string or bytes, and its [`size`](#sizes)), the distance each comparison guarding a recursive call bounds (`i < len src` gives `len src - i`, `x < 0` gives `0 - x`), and the sum of two parameters' sizes; each alone, then pairs compared lexicographically. The first that every recursive call makes smaller is the measure. So a function with a list of what is left to do needs no `decreasing`: putting an item's parts in its place leaves a smaller list, though it may be a longer one.

```checkers
enum Rose
    Tip
    Branch xs : xs~List Rose

fn count todo -> n : todo~List Rose, n~Nat
    match todo
        []                -> 0
        Tip :: rest       -> 1 + count rest
        Branch xs :: rest -> 1 + count (xs ++ rest)
```

A parameter taken apart with `[]` and `x :: rest` at a type other than a list ([sequence patterns](patterns.md#sequence-patterns)) needs no `decreasing`: `uncons` promises that the rest's `size` is smaller.

```checkers
fn fib n -> r : n~Nat, r~Nat
    if n < 2 then n else fib (n - 1) + fib (n - 2)

fn count_up i n -> r : i~Nat, n~Nat, r~Nat
    if i < n then count_up (i + 1) n else i
```

If none works, the error (E0301) names the measures tried and, for each, a call it couldn't be shown smaller at:

```checkers,compile_fail,E0301
fn collatz n -> r : n~Nat, r~Nat
    if n <= 1 then 0 else if n % 2 == 0 then 1 + collatz (n / 2) else 1 + collatz (3 * n + 1)
```

## `partial`

A function declared `partial fn` need not finish: a server's loop (a function whose action reads a request, answers it, and runs its own action again until the input ends), an interpreter, `collatz`. It is checked like any other function, except for termination. A function that isn't partial can't call a partial one, nor can a `par` component (E0302), and specifications and proofs can't mention one, so nothing that is proved depends on code that may not finish. `main` may be `partial`.

```checkers
partial fn collatz n -> r : n~Nat, r~Nat
    if n <= 1 then 0 else if n % 2 == 0 then 1 + collatz (n / 2) else 1 + collatz (3 * n + 1)
```

## Lemmas

A lemma that uses itself is a proof by induction, and must terminate the same way: structurally, with `decreasing` on the first line of its proof (the measure is part of the proof), or with a measure guessed as for a function ([Proofs](proofs.md#induction)). A lemma about a function that recurses on a position is proved by induction on the same measure:

```checkers
fn walk n x -> r : n~Nat, x~Nat, x <= n, r~Nat
    if x < n then walk n (x + 1) else x

lemma walk_end n x : n~Nat, x~Nat, x <= n
    ensures walk n x == n
    proof
        decreasing n - x
        if x < n then have walk_end n (x + 1) else auto
```

Without the `decreasing` line, `n - x` would be guessed from the guard `x < n`. An instance's lemma gives its measure the same way, on the first line of its proof.
