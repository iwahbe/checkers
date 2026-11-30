# An `IO` type written in Checkers (`monad_io/io.ck`): abstract, an
# instance of a `Monad` class (`monad_io/monad.ck`), holding a function
# that does the action. Actions are built with `bind` and run from `main`:
# two lines read and printed, a function generic over any monad at `IO`
# and at `Option`, and a loop to the end of input.
module monad_io

import std.system (System, ExitCode)
import std.terminal (Term)
import std.string (debug)
import monad_io.monad (Monad, map_m, bind, pure)
import monad_io.io (IO)
import monad_io.io

fn echo_two term -> r : term~Term, r~IO Unit
    bind (io.read_line term) $ \first ->
        bind (io.read_line term) $ \second ->
            bind (io.print_line (debug first) term) $ \_ ->
                io.print_line (debug second) term

fn half n -> r : n~Int, r~Option Int
    if n % 2 == 0 then Some (n / 2) else None

check map_m half [2, 4] == Some [1, 2]

# At most `n` more lines: total, by `n`.
fn at_most n term -> r : n~Nat, term~Term, r~IO Unit
    if n == 0
        pure ()
    else
        bind (io.read_line term) $ \l ->
            match l
                Ok (Some b) -> bind (io.print_line (debug b) term) $ \_ -> at_most (n - 1) term
                _           -> pure ()

# Every line left: `partial`, as nothing gets smaller.
partial fn every term -> r : term~Term, r~IO Unit
    bind (io.read_line term) $ \l ->
        match l
            Ok (Some b) -> bind (io.print_line (debug b) term) $ \_ -> every term
            _           -> io.print_line "the end" term

export partial fn main args sys -> code : args~List String, sys~System, code~ExitCode
    let term = sys.term
    io.run (echo_two term)
    let lengths = io.run (map_m (\_ -> io.read_length term) [(), ()])
    io.run (io.print_line (debug lengths) term)
    io.run (io.print_line (debug (map_m half [2, 3])) term)
    io.run (at_most 1 term)
    io.run (every term)
    Success
