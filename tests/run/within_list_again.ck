module within_list_again

# The directory of an `Fs` confined by `files.within` lists all its entries
# every time, by any path that names it: each listing starts at its first
# entry.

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

fn list path fs term -> r : path~Bytes, fs~Fs, term~Term, r~Io Unit
    do
        res <- files.list path fs
        terminal.print_line (debug res) term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, fs, proc = p } = sys
    let d = files.within b"within_list_again.tmp" fs
    let again = files.within b"." d
    do
        sh b"rm -rf within_list_again.tmp && mkdir -p within_list_again.tmp/sub && touch within_list_again.tmp/a && ln -s .. within_list_again.tmp/sub/up" p
        list b"." d term
        list b"." d term
        list b"" d term
        list b"sub/up" d term
        list b"sub/up" d term
        list b"." again term
        list b"." again term
        sh b"rm -rf within_list_again.tmp" p
        pure Success
