module os_names

# Each entry of a directory, read by the name `files.list` gives: names are
# the operating system's bytes, so each names its file.

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.files
import std.files (Fs, Entry)
import std.bytes
import std.terminal
import std.terminal (Term)

fn read_each dir es fs term -> r : dir~Bytes, es~List Entry, fs~Fs, term~Term, r~Io Unit
    match es
        []        -> pure ()
        e :: rest ->
            do
                got <- files.read (dir ++ b"/" ++ e.name) fs
                match got
                    Ok b    -> terminal.print_line (bytes.quote e.name ++ ": " ++ bytes.quote b) term
                    Err err -> terminal.print_line (bytes.quote e.name ++ ": " ++ files.describe err) term
                read_each dir rest fs term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    match args
        [dir] ->
            do
                listed <- files.list dir sys.fs
                match listed
                    Ok es -> read_each dir es sys.fs sys.term
                    Err e -> terminal.print_line (files.describe e) sys.term
                pure Success
        _     -> pure (Failure 2)
