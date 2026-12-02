module within_opens

# `files.within` opens its directory when its action runs, not when the
# action is made, and the `Fs` it gives stays on that directory after
# another is put in its place.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.files (Fs)
import std.proc (Proc)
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
    let opening = files.within b"within_opens.tmp/d" fs
    do
        sh b"rm -rf within_opens.tmp && mkdir -p within_opens.tmp/d && echo old > within_opens.tmp/d/x" p
        opened <- opening
        sh b"cd within_opens.tmp && mv d old && mkdir d && echo new > d/x" p
        match opened
            Ok d  -> read d term
            Err e -> terminal.print_line (files.describe e) term
        sh b"rm -rf within_opens.tmp" p
        pure Success
