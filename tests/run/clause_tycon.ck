module clause_tycon

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.terminal (Term)

# `Box a`, its header's clause about `a` only, is a `Functor`: values of it
# are mapped, generically too, and shown.

enum Box a v : Ord a
    Box key val : key~a, val~v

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

fn doubled xs -> r : Functor f, xs~f Int, r~f Int
    fmap (\n -> n * 2) xs

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (doubled (Box "k" 21))) sys.term
        terminal.print_line (debug (fmap debug (Box 1 2))) sys.term
        pure Success
