module par_pure

import std.io (Io)
import std.collection.list
import std.terminal
import std.terminal (Term)

# The components of `par` run in parallel: they call no `partial`
# function. Every function is pure, so actions may be built in one: an
# action built runs nothing.
fn say s term -> n : s~String, term~Term, n~Io Nat
    do
        terminal.print_line s term
        pure 1

fn direct term -> p : term~Term, p~(Io Nat, Io Nat)
    par (say "first" term, say "second" term)

fn by_value term -> p : term~Term, p~(Term, Nat)
    par (term, 1)

fn by_closure term -> p : term~Term, p~(Io Nat, Nat)
    let out = \s -> say s term
    par (out "first", 2)

fn by_argument xs term -> p : xs~List String, term~Term, p~(List (Io Nat), Nat)
    par (list.map (\s -> say s term) xs, 2)

partial fn spin n -> r : n~Nat, r~Nat
    spin n

partial fn by_call n -> p : n~Nat, p~(Nat, Nat)
    par (spin n, n)

partial fn by_local n -> p : n~Nat, p~(Nat, Nat)
    let k = \x -> spin x
    par (n, k n)

partial fn by_function_value xs -> p : xs~List Nat, p~(List Nat, Nat)
    par (list.map spin xs, 1)

# Values already computed (a `partial` function's result), and a function
# parameter called, are accepted.
partial fn by_result n -> p : n~Nat, p~(Nat, Nat)
    let r = spin n
    par (r, r + 1)

fn pure_parts xs -> p : xs~List Nat, p~(Nat, Nat)
    par (len xs, len xs + 1)

fn by_parameter f -> p : f~Nat -> Nat, p~(Nat, Nat)
    par (f 1, f 2)
