module echo

# Number the lines of standard input; `partial` because input may not end.

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files
import std.string (debug)

partial fn number n term -> r : n~Nat, term~Term, r~Io Unit
    do
        line <- terminal.read_line term
        match line
            Ok (Some l) ->
                do
                    terminal.write (debug n ++ ": ") term
                    terminal.write_bytes l term
                    terminal.write "\n" term
                    number (n + 1) term
            Ok None     -> pure ()
            Err e       -> terminal.eprint_line (files.describe e) term

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        number 1 sys.term
        match args
            [] -> pure Success
            _  -> pure (if len args < 245 then Failure (len args + 10) else Failure 255)
