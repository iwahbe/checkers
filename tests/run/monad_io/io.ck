# An action: a function that does it when given `()`. Abstract, so only
# this module's functions make one or run one.
module monad_io.io

import std.terminal (Term)
import std.terminal
import std.files (IoError)
import monad_io.monad (Monad)

export abstract record IO +a
    step~(Unit -> a)

instance Monad IO
    fn pure x
        IO (\_ -> x)
    fn bind mx k
        IO $ \u ->
            let x = mx.step u
            (k x).step u

# Each action keeps the `Term` it was made with.
export fn print_line s term -> r : s~String, term~Term, r~IO Unit
    IO (\_ -> terminal.print_line s term)

export fn read_line term -> r : term~Term, r~IO (Result (Option Bytes) IoError)
    IO (\_ -> terminal.read_line term)

# How many bytes a line read has: 0 at the end of input or an error.
export fn read_length term -> r : term~Term, r~IO Nat
    IO $ \_ ->
        match terminal.read_line term
            Ok (Some l) -> len l
            _           -> 0

export fn run mx -> r : mx~IO a, r~a
    mx.step ()
