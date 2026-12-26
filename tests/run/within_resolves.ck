module within_resolves

# `files.within` touches nothing: each operation through the `Fs` it gives
# finds the directory again, so a directory put in its place after the `Fs`
# was made is the one read, and a directory that isn't there is an error of
# the operation, not of `within`.

import std.system (System, ExitCode, Success, Proc)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files
import std.files (Fs)
import std.string (debug)
import std.proc

fn sh cmd p -> r : cmd~Bytes, p~Proc, r~Io Unit
    do
        _ <- proc.exec b"sh" [b"-c", cmd] p
        pure ()

fn read fs term -> r : fs~Fs, term~Term, r~Io Unit
    do
        res <- files.read b"x" fs
        match res
            Ok b  -> terminal.print_line (debug b) term
            Err e -> terminal.print_line (files.describe e) term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, fs, proc = p } = sys
    let missing = files.within b"within_resolves.tmp/missing" fs
    do
        sh b"rm -rf within_resolves.tmp && mkdir -p within_resolves.tmp/d && echo old > within_resolves.tmp/d/x" p
        let d = files.within b"within_resolves.tmp/d" fs
        sh b"cd within_resolves.tmp && mv d old && mkdir d && echo new > d/x" p
        read d term
        read missing term
        sh b"rm -rf within_resolves.tmp" p
        pure Success
