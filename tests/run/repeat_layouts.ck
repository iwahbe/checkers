# `array.repeat` in every layout, at the edges of each width, the count
# known only at run time: packed copies of a number, one word per element
# for a value on the heap (each a reference to it, all released at exit)
# and for a number no fixed width holds, and no elements at all.
module repeat_layouts

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.array
import std.collection.list
import std.string (debug)

fn show x term -> r : x~a, term~Term, r~Io Unit
    terminal.print_line (debug x) term

fn by_u8 n x -> r : n~Nat, x~U8, r~Array U8
    array.repeat n x

fn by_i8 n x -> r : n~Nat, x~I8, r~Array I8
    array.repeat n x

fn by_bool n x -> r : n~Nat, x~Bool, r~Array Bool
    array.repeat n x

fn by_u16 n x -> r : n~Nat, x~U16, r~Array U16
    array.repeat n x

fn by_u32 n x -> r : n~Nat, x~U32, r~Array U32
    array.repeat n x

fn by_i32 n x -> r : n~Nat, x~I32, r~Array I32
    array.repeat n x

fn by_u64 n x -> r : n~Nat, x~U64, r~Array U64
    array.repeat n x

fn by_i64 n x -> r : n~Nat, x~I64, r~Array I64
    array.repeat n x

fn by_word n x -> r : n~Nat, x~a, r~Array a
    array.repeat n x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        let n = len args
        show (by_u8 n 255) t
        show (by_i8 n (-128)) t
        show (by_bool n True) t
        show (by_u16 n 65535) t
        show (by_u32 n 4294967295) t
        show (by_i32 n (-2147483648)) t
        show (by_u64 n 18446744073709551615) t
        show (by_i64 n (-9223372036854775808)) t
        show (by_word n (debug n ++ " words")) t
        show (by_word n 340282366920938463463374607431768211456) t
        show (by_word 0 (debug n ++ " words")) t
        pure Success
