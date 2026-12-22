module plain_product

# A record whose fields are exactly its type parameters is a plain product,
# laid out as a tuple is: one flat object, its last field in place, a field
# of that field a word further on. `plain_product_tuple` builds the same
# values as tuples, and is given the same memory.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

record Two a b
    x~a
    y~b

fn build n acc -> r : n~Nat, acc~List (Two Int (Two Int Int)), r~List (Two Int (Two Int Int))
    if n == 0 then acc else build (n - 1) (Two n (Two (n + 1) (n + 2)) :: acc)

fn total xs -> r : xs~List (Two Int (Two Int Int)), r~Int
    match xs
        []      -> 0
        t :: ts -> t.x + t.y.x + t.y.y + total ts

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let xs = build (blackbox 1000) []
        terminal.print_line (debug (total xs)) sys.term
        pure Success
