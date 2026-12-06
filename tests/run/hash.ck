# `std.hash`: equal values hash equally, whether built when compiling or
# when running, and nearby values hash differently.
module hash

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.array
import std.list
import std.set
import std.hash (Hash, hash)
import std.string (debug)

fn show x term -> r : x~a, term~Term, r~Io Unit
    terminal.print_line (debug x) term

fn same x y -> r : Hash a, x~a, y~a, r~Bool
    hash x == hash y

fn ok n -> r : n~Int, r~Result Int Int
    Ok n

fn err n -> r : n~Int, r~Result Int Int
    Err n

# The numbers from `n` down to 1.
fn down n -> r : n~Nat, r~List Int
    if n == 0 then [] else n :: down (n - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        let n = list.length args
        show (same (n + 5) 5, same (n + (-5)) (-5), same (n + 1) 2) t
        show (same (n == 0) True, same (n == 0) False) t
        show (same (debug (n + 12)) "12", same "ab" "ba", same "" "a") t
        show (same (down (n + 3)) [3, 2, 1], same [n] [n, n], same [] [n]) t
        show (same (array.from_list (down (n + 2))) (array.from_list [2, 1]), same (array.from_list [n]) (array.from_list [1])) t
        show (same (Some n) (Some 0), same (Some n) None, same (Some n) (Some 1)) t
        show (same (ok n) (Ok 0), same (ok n) (Err 0), same (err n) (Err 0)) t
        show (same (n, "a", True) (0, "a", True), same (n, 1) (1, n)) t
        show (hash (n + 1000000) < 2305843009213693951) t
        show (Seq.len (set.from_list (list.map (\k -> hash k) (down (n + 10000))))) t
        show (Seq.len (set.from_list (list.map (\k -> hash (debug k)) (down (n + 10000))))) t
        pure Success
