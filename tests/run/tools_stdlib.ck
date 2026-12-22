module tools_stdlib

# The standard library additions for the build tool and formatter (#582).

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files
import std.files (Entry)
import std.string
import std.bytes
import std.env
import std.proc
import std.string (debug)

fn show_entries es term -> r : es~List Entry, term~Term, r~Io Unit
    match es
        []        -> pure ()
        e :: rest ->
            do
                terminal.write_bytes (e.name ++ (if e.dir then b"/\n" else b"\n")) term
                show_entries rest term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, fs, env = e, proc = p } = sys
    do
        terminal.write "no newline, " term
        terminal.write_bytes b"then bytes\n" term
        terminal.print_line (string.concat ["con", "cat", "", "enated"]) term
        let src = b"hello, world"
        terminal.print_line (debug (bytes.slice src 7 12)) term
        terminal.print_line (debug (bytes.concat [b"ab", b"", b"cd"])) term
        terminal.print_line (debug (string.from_utf8 b"caf\xc3\xa9")) term
        terminal.print_line (debug (string.from_utf8 b"\xff")) term
        data <- files.list b"data" fs
        match data
            Ok es -> show_entries es term
            Err x -> terminal.print_line (files.describe x) term
        missing <- files.list b"missing" fs
        match missing
            Ok _  -> terminal.print_line "?" term
            Err x -> terminal.print_line (files.describe x) term
        path <- env.get b"PATH" e
        match path
            Some _ -> terminal.print_line "PATH: set" term
            None   -> terminal.print_line "PATH: unset" term
        unset <- env.get b"CHECKERS_TEST_UNSET" e
        terminal.print_line (debug unset) term
        exe <- env.executable e
        match exe
            Some _ -> terminal.print_line "executable: known" term
            None   -> terminal.print_line "executable: unknown" term
        child <- proc.exec b"sh" [b"-c", b"echo from a child; exit 3"] p
        terminal.print_line (debug child) term
        missing_program <- proc.exec b"no-such-program-checkers" [] p
        match missing_program
            Ok _  -> terminal.print_line "?" term
            Err x -> terminal.print_line (files.describe x) term
        pure Success
