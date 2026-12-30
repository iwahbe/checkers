module build_sequences

import std.collection.list
import std.hint
import std.string (debug)
import std.system (Success)
import std.terminal

# The numbers from `n` up to `m`, in any sequence of them.
fn upto n m -> r : Build s, Seq.Elem s == Int, n~Int, m~Int, r~s
    decreasing if n < m then m - n else 0
    if n < m then n :: upto (n + 1) m else []

fn mapped f xs -> r : Seq s, Build t, f~(Seq.Elem s -> Seq.Elem t), xs~s, r~t
    match xs
        []        -> []
        x :: rest -> f x :: mapped f rest

# `ys` says what the sequence is, once `1 :: ys` is part of it.
fn before ys -> r : ys~Array Int, r~(Array Int, Int)
    let xs = 0 :: 1 :: ys
    (xs, len xs)

export fn main args sys
    do
        let term = sys.term
        let n = hint.blackbox 5
        terminal.print_line (debug (the (Array Int) [n, n + 1, n])) term
        terminal.print_line (debug (n :: the (Array Int) [1, 2])) term
        terminal.print_line (debug (the Bytes (hint.blackbox 7 :: hint.blackbox 8 :: b"a"))) term
        terminal.print_line [hint.blackbox c'a', c'€', hint.blackbox c'😀'] term
        terminal.print_line (debug (the (List Int) (upto 0 n), the (Array Int) (upto 0 n))) term
        terminal.print_line (mapped (\c -> if c == c'a' then c'b' else c) "banana") term
        terminal.print_line (debug (len (the (Array Int) (upto 0 (hint.blackbox 100000))))) term
        terminal.print_line (debug (the (Array (Array Int)) [[], [n], []])) term
        terminal.print_line (debug (before [n])) term
        pure Success
