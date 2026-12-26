module debug_computed_type

# A field whose type a function gives (`x~pick b`), at any depth of the
# field's type, shows as that type says: a `String` as text, `Bytes` as numbers.
# So does one that another module gives without showing its body.

import computed_type.lib (text)
import computed_type.lib
import std.collection.array
import std.io (Io)
import std.string (debug)
import std.system (System, ExitCode, Success)
import std.terminal

fn pick b -> r : b~Bool, r~Type
    if b then String else Bytes

fn both a b -> r : a~Bool, b~Bool, r~Type
    if a then pick b else List (pick b)

enum Kind
    Text
    Raw
    Packed

fn of_kind k -> r : k~Kind, r~Type
    match k
        Text   -> String
        Raw    -> Bytes
        Packed -> Array U8

# One that calls itself.
fn chain n -> r : n~Nat, r~Type
    if n == 0 then String else (Int, chain (n - 1))

record Direct
    b~Bool
    x~pick b

export record Elsewhere
    b~Bool
    x~lib.pick b

record Inside
    b~Bool
    x~List (pick b)

record InsideIf
    b~Bool
    x~List (if b then String else Bytes)

record Two
    a~Bool
    b~Bool
    x~both a b

record ByKind
    k~Kind
    x~of_kind k
    y~(of_kind k, Int)

record Chained
    n~Nat
    x~chain n

# Stored as its one field, its type from the type's argument.
record One b : b~Bool
    x~pick b

record OneInside b : b~Bool
    x~List (pick b)

# Each needs the other's argument.
record Even b : b~Bool
    next~Option (Odd b)

record Odd b : b~Bool
    nexts~List (Even b)
    x~pick b

fn one s -> r : s~String, r~One True
    One s

fn one_inside s -> r : s~String, r~OneInside True
    OneInside [s]

fn even s -> r : s~String, r~Even True
    Even (Some (Odd [] s))

fn picked s -> r : s~String, r~pick True
    s

fn shown x -> s : x~a, s~String
    debug x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        terminal.print_line (debug (Direct True "a", Direct False b"a")) t
        terminal.print_line (debug (Inside True ["a"], Inside False [b"a"])) t
        terminal.print_line (debug (InsideIf True ["a"])) t
        terminal.print_line (debug (Two True True "a", Two False True ["a"])) t
        terminal.print_line (debug (ByKind Text "a" ("b", 1), ByKind Raw b"a" (b"b", 1))) t
        terminal.print_line (debug (ByKind Packed (array.from [97]) (array.from [98], 1))) t
        terminal.print_line (debug (Chained 2 (1, 2, "a"))) t
        terminal.print_line (debug (one "a", one_inside "a")) t
        terminal.print_line (debug (even "a")) t
        terminal.print_line (shown [picked "a"]) t
        terminal.print_line (shown (text "a", Elsewhere True (text "a"), Elsewhere False (lib.number 1))) t
        terminal.print_line (shown (Direct True "a")) t
        pure Success

lemma shown_when_compiling
    ensures shown (Direct True "a") == "Direct True \"a\"" and shown (one_inside "a") == "OneInside [\"a\"]"
