module par_pure

import std.cown (Sched)
import std.future
import std.list
import std.terminal (Term)

# The components of `par` must be pure: no capabilities, no `partial` calls.
fn say s term -> n : s~String, term~Term, n~Nat
    terminal.print_line s term
    1

fn direct term -> p : term~Term, p~(Nat, Nat)
    par (say "first" term, say "second" term)

fn by_value term -> p : term~Term, p~(Term, Nat)
    par (term, 1)

fn by_closure term -> p : term~Term, p~(Nat, Nat)
    let out = \s -> say s term
    par (out "first", 2)

fn by_argument xs term -> p : xs~List String, term~Term, p~(List Nat, Nat)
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

# Pure components are accepted: values already computed (a future, a
# `partial` function's result), and a function parameter called.
fn by_future sched -> p : sched~Sched, p~(Int, Nat)
    let later = future.fork sched (\_ -> 1)
    par (future.join later, 2)

partial fn by_result n -> p : n~Nat, p~(Nat, Nat)
    let r = spin n
    par (r, r + 1)

fn pure xs -> p : xs~List Nat, p~(Nat, Nat)
    par (list.length xs, list.length xs + 1)

fn by_parameter f -> p : f~Nat -> Nat, p~(Nat, Nat)
    par (f 1, f 2)
