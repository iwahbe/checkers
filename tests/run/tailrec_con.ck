# A constructor around a recursive call: the call runs in constant stack,
# and what the fields compute runs in the same order.
module tailrec_con

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.list
import std.string (debug)

fn build n -> r : n~Nat, r~List Nat
    if n == 0 then [] else n :: build (n - 1)

enum Tree
    Leaf
    Node l x r : l~Tree, x~Nat, r~Tree

# The call in a different field on each path.
fn insert x t -> r : x~Nat, t~Tree, r~Tree
    match t
        Leaf       -> Node Leaf x Leaf
        Node l y r -> if x < y then Node (insert x l) y r else Node l y (insert x r)

fn insert_all xs t -> r : xs~List Nat, t~Tree, r~Tree
    match xs
        []      -> t
        x :: ys -> insert_all ys (insert x t)

fn walk t -> r : t~Tree, r~List Nat
    match t
        Leaf       -> []
        Node l x r -> walk l ++ [x] ++ walk r

fn noisy n term -> r : n~Nat, term~Term, r~Io Nat
    do
        terminal.print_line (debug n) term
        pure n

enum Chain
    End
    Link rest x : rest~Chain, x~Nat

# A field after the call that does something: it runs after the call.
fn after n term -> r : n~Nat, term~Term, r~Io Chain
    if n == 0
        pure End
    else
        do
            rest <- after (n - 1) term
            x <- noisy n term
            pure (Link rest x)

# A field before the call: it runs before.
fn before n term -> r : n~Nat, term~Term, r~Io (List Nat)
    if n == 0
        pure []
    else
        do
            x <- noisy n term
            rest <- before (n - 1) term
            pure (x :: rest)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        terminal.print_line (debug (len (build 10000000))) term
        terminal.print_line (debug (walk (insert_all [5, 2, 8, 1, 9, 3, 7] Leaf))) term
        chain <- after 3 term
        terminal.print_line (debug chain) term
        numbers <- before 3 term
        terminal.print_line (debug numbers) term
        pure Success
