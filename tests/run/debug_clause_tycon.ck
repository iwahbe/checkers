module debug_clause_tycon

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.terminal (Term)

# Generic code shows values of a type constructor parameter applied, `f
# Meters`, where `f` is `Box String`: a type whose header's clause is kept
# after the parameter left open. `Meters` is stored as its field, so it shows
# as its constructor only by its type.

enum Box a v : Ord a
    Box key val : key~a, val~v

record Meters
    m~Nat

instance Functor (Box a)
    fn fmap g b
        match b
            Box k x -> Box k (g x)
    lemma fmap_id b
        proof
            auto
    lemma fmap_comp g h b
        proof
            auto

fn by_param xs -> r : xs~f Meters, r~String
    debug xs

fn by_recursion n xs -> r : n~Nat, xs~f Meters, r~String
    if n == 0 then debug xs else by_recursion (n - 1) xs

fn by_class n xs -> r : n~Nat, Functor f, xs~f Nat, r~String
    if n == 0 then debug (fmap (\m -> Meters m) xs) else by_class (n - 1) xs

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (by_param (Box "a" (Meters 1))) sys.term
        terminal.print_line (by_recursion (len args) (Box "b" (Meters 2))) sys.term
        terminal.print_line (by_class (len args) (Box "c" 3)) sys.term
        pure Success
