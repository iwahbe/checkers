module join_refinements

# An `if` whose type is inferred has its branches' join: refinements by the
# disjunction of their predicates, each under its branch's condition, at any
# depth, whichever branch is first.

import std.cown (Cown)

type Even = n~Int, n % 2 == 0
type Odd = n~Int, n % 2 == 1

fn either c e o -> r : c~Bool, e~Even, o~Odd, r~(n~Int, n % 2 == 0 or n % 2 == 1)
    let x = if c then e else o
    x

# The type says which branch gives what.
fn pick c e o -> r : c~Bool, e~Even, o~Odd, r~Int, c implies r % 2 == 0
    let x = if c then e else o
    x

# An arm's condition outside it: which constructor.
fn by_match k e o -> r : k~Option Int, e~Even, o~Odd, r~Int, k == None implies r % 2 == 1
    let x = match k
        Some _ -> e
        None   -> o
    x

# E0450: an `Odd` may be the value.
fn either_bad c e o -> r : c~Bool, e~Even, o~Odd, r~Even
    let x = if c then e else o
    x

fn lists c es os -> r : c~Bool, es~List Even, os~List Odd, r~List (n~Int, n % 2 == 0 or n % 2 == 1)
    let x = if c then es else os
    x

# E0450: a branch without a refinement leaves none.
fn plain c e n -> r : c~Bool, e~Even, n~Int, r~Even
    let x = if c then e else n
    x

# Numbers: the hull of their ranges.
fn lit c -> r : c~Bool, r~(n~Nat, 1 <= n, n <= 8)
    let x = if c then 1 else 8
    x

fn str s -> r : s~String, r~String
    s

# E0201, showing the join, and an arm's condition.
fn show_it c e o -> r : c~Bool, e~Even, o~Odd, r~String
    let x = if c then e else o
    str x

fn show_match k e o -> r : k~Option Int, e~Even, o~Odd, r~String
    let x = match k
        Some _ -> e
        None   -> o
    str x

# A cown's contents must match: no join, each branch against the first.
fn cowns c a b -> r : c~Bool, a~Cown Even, b~Cown Odd, r~Unit
    let x = if c then a else b
    ()

# Ranges with a gap between them: each one, not the hull.
fn gap c -> r : c~Bool, r~(n~Nat, n <= 2 or 7 <= n), r <= 8
    let x = if c then 1 else 8
    x
