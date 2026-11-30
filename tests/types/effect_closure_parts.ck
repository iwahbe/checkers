module effect_closure_parts

# A closure that captured a capability has effects wherever it is called
# from: a field, a part a `match` takes, a tuple's component, a value of a
# type parameter. Each call is a value of its own.

import std.files (IoError)
import std.terminal (Term)

fn need x y -> r : x~a, y~a, x == y, r~Unit
    ()

record Reader
    read~(Unit -> Result (Option Bytes) IoError)

fn by_field term -> r : term~Term, r~Unit
    let k = Reader (\_ -> terminal.read_line term)
    need (k.read ()) (k.read ())

fn by_option term n -> r : term~Term, n~Nat, r~Unit
    match if n == 0 then Some (\_ -> terminal.read_line term) else None
        Some g -> need (g ()) (g ())
        None   -> ()

fn by_list term n -> r : term~Term, n~Nat, r~Unit
    match if n == 0 then [\_ -> terminal.read_line term] else []
        g :: _ -> need (g ()) (g ())
        []     -> ()

fn by_tuple term -> r : term~Term, r~Unit
    match (\_ -> terminal.read_line term, 0)
        (g, _) -> need (g ()) (g ())

fn by_try term n -> r : term~Term, n~Nat, r~Option Unit
    let g = try (if n == 0 then Some (\_ -> terminal.read_line term) else None)
    Some (need (g ()) (g ()))

record Box a
    item~a

fn by_parameter term -> r : term~Term, r~Unit
    let b = Box (\_ -> terminal.read_line term)
    need (b.item ()) (b.item ())

fn by_let_field term -> r : term~Term, r~Unit
    let k = Reader (\_ -> terminal.read_line term)
    let g = k.read
    need (g ()) (g ())

# A closure that captured none is a function of its arguments.
record Adder
    add~(Nat -> Nat)

fn pure_field n -> r : n~Nat, r~Unit
    let k = Adder (\x -> x + n)
    need (k.add 1) (k.add 1)

fn pure_option n -> r : n~Nat, r~Unit
    match if n == 0 then Some (\x -> x + n) else None
        Some g -> need (g 1) (g 1)
        None   -> ()
