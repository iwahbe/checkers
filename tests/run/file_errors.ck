module file_errors

# `read_line` tells the end of a file from a read that failed, keeping the
# file either way, and `close` reports what it couldn't write out.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files
import std.files (File, IoError)
import std.proc
import std.proc (Streams, Spawned, Pipe, Discard)
import std.string (debug)

fn closed what act term -> u : what~String, act~own (Io (Result IoError Unit)), term~Term, u~Io Unit
    do
        r <- act
        match r
            Ok _  -> terminal.print_line (what ++ ": closed") term
            Err e -> terminal.print_line (what ++ ": close failed: " ++ files.describe e) term

partial fn lines what f term -> u : what~String, f~File, term~Term, u~Io Unit
    do
        (r, f) <- files.read_line f
        match r
            Ok (Some l) ->
                do
                    terminal.print_line (what ++ ": " ++ debug l) term
                    lines what f term
            Ok None     ->
                do
                    terminal.print_line (what ++ ": the end") term
                    closed what (files.close f) term
            Err e       ->
                do
                    terminal.print_line (what ++ ": read failed: " ++ files.describe e) term
                    closed what (files.close f) term

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { fs, term, proc = p } = sys
        files.write b"errors.tmp" b"one\nbad \xff\nlast" fs
        opened <- files.open b"errors.tmp" fs
        match opened
            Ok f  -> lines "file" f term
            Err e -> terminal.print_line (files.describe e) term
        # A directory opens, but reading it fails.
        dir <- files.open b"." fs
        match dir
            Ok f  -> lines "directory" f term
            Err e -> terminal.print_line (files.describe e) term
        # What is written to a child that has ended goes nowhere: `close`, writing
        # it out, says so.
        spawned <- proc.spawn b"true" [] (Streams Pipe Discard Discard) p
        match spawned
            Ok (Spawned child to () ()) ->
                do
                    proc.wait child
                    (_, to) <- files.write_line "lost" to
                    closed "pipe" (files.close to) term
            Err e                       -> terminal.print_line (files.describe e) term
        stdout <- terminal.stdout term
        (_, out) <- files.write_line "through stdout" stdout
        closed "stdout" (files.close out) term
        created <- files.create b"errors.tmp" fs
        match created
            Ok f  ->
                do
                    (_, f) <- files.write_line "written" f
                    closed "errors.tmp" (files.close f) term
            Err e -> terminal.print_line (files.describe e) term
        proc.exec b"rm" [b"errors.tmp"] p
        pure Success
