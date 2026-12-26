module parse_decimal

# Numbers read from the front of bytes, lists of bytes and strings, and how
# many tokens are left after each.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.collection.list
import std.decimal
import std.decimal (Decimal, DecimalError)
import std.parse (Parsable)
import std.string (debug)

fn shown r -> t : Seq s, r~Result DecimalError (Decimal, s), t~String
    match r
        Ok (d, rest) -> decimal.render d ++ ", " ++ debug (Seq.len rest) ++ " left"
        Err e        -> debug e

fn both b term -> r : b~Bytes, term~Term, r~Io Unit
    do
        terminal.print_line (shown (Parsable.parse b Decimal Int)) term
        terminal.print_line (shown (Parsable.parse (list.from b) Decimal Int)) term

export fn main args sys -> code
    do
        let System { term } = sys
        both b"12.5" term
        both b"-0.001x" term
        both b"1e30" term
        both b"-12.50e-3]" term
        both b"1E+2," term
        both b"1.x" term
        both b"012" term
        both b"7e" term
        both b"-" term
        both b"x" term
        both b"" term
        terminal.print_line (shown (Parsable.parse "2.5e1 apples" Decimal Int)) term
        terminal.print_line (shown (Parsable.parse "€1" Decimal Int)) term
        pure Success
