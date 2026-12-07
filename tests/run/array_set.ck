module array_set

# `array.set` in place and by copying, at each layout: words (numbers,
# and strings, which the array holds references to), bytes, and numbers
# packed in 1, 2, 4 and 8 bytes. In place when the array isn't shared or a
# slice and its layout holds the element; else a copy, the array unchanged.
# A constant array is the program's, shared: `ends` copies it at its first
# `set`, and sets the copy in place at its second.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.array
import std.list
import std.string (debug)
import std.hint (blackbox)

fn show xs term -> r : xs~Array a, term~Term, r~Io Unit
    terminal.print_line (debug (list.from xs) ++ " as " ++ debug xs) term

# Each element from `i` on set to `x`, at a type parameter.
fn fill xs i x -> r : xs~Array a, i~Nat, i <= len xs, x~a, r~Array a, len r == len xs
    decreasing len xs - i
    if i < len xs then fill (array.set xs i x) (i + 1) x else xs

# The first and last elements set, in place if `xs` isn't shared.
fn ends xs x y -> r : xs~Array a, len xs > 0, x~a, y~a, r~Array a
    array.set (array.set xs 0 x) (len xs - 1) y

fn of_u8 xs -> r : xs~List U8, r~Array U8
    array.from_list xs

fn of_i8 xs -> r : xs~List I8, r~Array I8
    array.from_list xs

fn of_u16 xs -> r : xs~List U16, r~Array U16
    array.from_list xs

fn of_u32 xs -> r : xs~List U32, r~Array U32
    array.from_list xs

fn of_i32 xs -> r : xs~List I32, r~Array I32
    array.from_list xs

fn of_u64 xs -> r : xs~List U64, r~Array U64
    array.from_list xs

fn of_i64 xs -> r : xs~List I64, r~Array I64
    array.from_list xs

fn zeros_u8 n -> r : n~Nat, r~Array U8
    array.repeat n 0

fn zeros_i32 n -> r : n~Nat, r~Array I32
    array.repeat n 0

fn widen xs -> r : xs~Array U8, r~Array U32
    xs

fn widen64 xs -> r : xs~Array I64, r~Array Int
    xs

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        show (ends (blackbox (of_u8 [1, 2, 3])) (blackbox 0) (blackbox 255)) t
        show (ends (blackbox (of_i8 [1, 2, 3])) (blackbox (-128)) (blackbox 127)) t
        show (ends (blackbox (array.from_list [True, True])) (blackbox False) (blackbox True)) t
        show (ends (blackbox (of_u16 [1, 2, 3])) (blackbox 0) (blackbox 65535)) t
        show (ends (blackbox (of_u32 [1, 2, 3])) (blackbox 0) (blackbox 4294967295)) t
        show (ends (blackbox (of_i32 [1, 2, 3])) (blackbox (-2147483648)) (blackbox 2147483647)) t
        show (ends (blackbox (of_u64 [1, 2, 3])) (blackbox 0) (blackbox 4611686018427387903)) t
        show (ends (blackbox (of_i64 [1, 2, 3])) (blackbox (-4611686018427387904)) (blackbox 4611686018427387903)) t
        show (ends (blackbox (array.from_list [1, 2, 3])) (blackbox (-1)) (blackbox 100000000000000000000)) t
        show (ends (blackbox (array.from_list ["a", "b", "c"])) (blackbox "x") (blackbox "y")) t
        # Numbers past a small integer's, stored packed by the runtime.
        show (ends (blackbox (of_u64 [1, 2, 3])) (blackbox 18446744073709551615) (blackbox 4611686018427387904)) t
        show (ends (blackbox (of_i64 [1, 2, 3])) (blackbox (-9223372036854775808)) (blackbox 9223372036854775807)) t
        # An element the layout doesn't hold: a copy, laid out wider.
        show (ends (blackbox (widen (of_u8 [1, 2, 3]))) (blackbox 300) (blackbox 4)) t
        show (ends (blackbox (widen64 (of_i64 [1, 2, 3]))) (blackbox 100000000000000000000) (blackbox 4)) t
        # In a loop, a fresh array of each layout.
        show (fill (array.repeat (blackbox 3) 0) 0 (blackbox 7)) t
        show (fill (zeros_u8 (blackbox 3)) 0 (blackbox 7)) t
        show (fill (zeros_i32 (blackbox 3)) 0 (blackbox (-7))) t
        show (fill (array.repeat (blackbox 3) "") 0 (blackbox "s")) t
        # Strings made when running, each replaced one freed when set.
        show (fill (fill (array.repeat (blackbox 2) "") 0 (debug (blackbox 12))) 0 (debug (blackbox 3))) t
        # Shared: each set copies, the array unchanged.
        let shared = blackbox (array.from_list ["a", "b", "c"])
        show (ends shared (blackbox "x") (blackbox "y")) t
        show shared t
        let bytes = blackbox (of_u16 [1, 2, 3])
        show (fill bytes 0 (blackbox 9)) t
        show bytes t
        # A slice: its elements are its array's, so a copy.
        let whole = blackbox (array.from_list [1, 2, 3, 4])
        show (ends (array.slice whole 1 3) (blackbox 8) (blackbox 9)) t
        show whole t
        pure Success
