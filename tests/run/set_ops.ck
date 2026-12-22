# Each function of `std.collection.set`, on sets built from the arguments' count, so
# they run when the program does.
module set_ops

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.list
import std.collection.set (Set)
import std.collection.set
import std.string (debug)

fn show x term -> r : x~a, term~Term, r~Io Unit
    terminal.print_line (debug x) term

fn elements s term -> r : s~Set Int, term~Term, r~Io Unit
    show (list.from s) term

# `k` numbers from `from`, `step` apart.
fn steps from step k -> r : from~Int, step~Int, k~Nat, r~List Int
    if k == 0 then [] else from :: steps (from + step) step (k - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        let n = len args
        let evens = set.from (steps n 2 10)
        let threes = set.from (list.reverse (steps n 3 7))
        elements set.empty t
        elements (set.singleton (n + 4)) t
        elements evens t
        elements threes t
        show (set.member 6 evens, set.member 7 evens, set.member 6 set.empty) t
        elements (set.insert 7 evens) t
        elements (set.insert 6 evens) t
        elements (set.remove 6 evens) t
        elements (set.remove 7 evens) t
        show (set.min evens, set.max evens, set.min threes, set.max threes) t
        show (set.min (set.remove 0 (set.singleton n)), set.max (set.remove 0 (set.singleton n))) t
        elements (set.union evens threes) t
        elements (set.intersection evens threes) t
        elements (set.difference evens threes) t
        elements (set.difference threes evens) t
        elements (set.union evens set.empty) t
        elements (set.intersection set.empty threes) t
        let (lo, found, hi) = set.split 6 evens
        elements lo t
        show found t
        elements hi t
        let (lo2, found2, hi2) = set.split 7 evens
        show (list.from lo2, found2, list.from hi2) t
        elements (set.range 3 12 evens) t
        elements (set.range 4 4 evens) t
        let odds = set.from [1, 3, 5, 7, 9]
        elements (set.range 3 7 odds) t
        elements (set.range 5 5 odds) t
        elements (set.union (set.range 1 5 odds) (set.range 5 9 odds)) t
        elements (set.from [5, 5, 1, 9, 1]) t
        elements (set.from [1, 1, 2, 3, 3, 3]) t
        show (Seq.len evens, Seq.len (set.union evens threes), Seq.len lo, Seq.len hi) t
        show (Seq.len (set.range 3 12 evens), Seq.len (set.from [1, 1, 2])) t
        show (at_least 10 evens, at_least 11 evens) t
        pure Success
