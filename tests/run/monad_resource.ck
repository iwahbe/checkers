# A `bind` whose continuation is called exactly once (`own`, §8.4) threads
# an open `File` through a chain of actions: each action that reads gives
# the file back, and the last closes it.
module monad_resource

import std.system (System, ExitCode)
import std.terminal (Term)
import std.terminal
import std.files (Fs, File, IoError)
import std.files
import std.string (debug)

# An action to run exactly once: it may hold a resource.
record IO a
    step~own (Unit -> a)

fn pure x -> r : x~own a, r~IO a
    IO (\_ -> x)

# `k` is called exactly once, with a value that may be a resource.
fn bind mx k -> r : mx~IO a, k~own (x~own a -> IO b), r~IO b
    IO $ \u ->
        let x = mx.step u
        (k x).step u

fn read_line f -> r : f~File, r~IO (Result (Option Bytes) IoError, File)
    IO (\_ -> files.read_line f)

fn close f -> r : f~File, r~IO (Result Unit IoError)
    IO (\_ -> files.close f)

fn print s term -> r : s~String, term~Term, r~IO Unit
    IO (\_ -> terminal.print_line s term)

fn run mx -> r : mx~IO a, r~a
    mx.step ()

fn two_lines f term -> r : f~File, term~Term, r~IO ExitCode
    bind (read_line f) $ \p ->
        let (first, f) = p
        bind (read_line f) $ \q ->
            let (second, f) = q
            bind (close f) $ \closed ->
                bind (print (debug first) term) $ \_ ->
                    bind (print (debug second) term) $ \_ ->
                        bind (print (debug closed) term) $ \_ ->
                            pure Success

export fn main args sys -> code : args~List String, sys~System, code~ExitCode
    let System { fs, term } = sys
    match files.open "data/poem.txt" fs
        Ok f  -> run (two_lines f term)
        Err _ -> Failure 1
