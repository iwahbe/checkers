module within_links

# An `Fs` confined by `files.within` follows a symbolic link that stays
# inside its directory, relative or absolute, and refuses one whose
# resolution leaves it, for every operation on paths.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.files (Fs, IoError)
import std.string (debug)
import std.string
import std.proc

# What an action gave: that it succeeded, or why not.
fn report what act term -> r : what~String, act~Io (Result IoError a), term~Term, r~Io Unit
    do
        res <- act
        match res
            Ok _  -> terminal.print_line (what ++ ": ok") term
            Err e -> terminal.print_line (what ++ ": " ++ files.describe e) term

fn read what path fs term -> r : what~String, path~String, fs~Fs, term~Term, r~Io Unit
    do
        res <- files.read (string.bytes path) fs
        match res
            Ok b  -> terminal.print_line (what ++ ": " ++ debug b) term
            Err e -> terminal.print_line (what ++ ": " ++ files.describe e) term

fn open path fs term -> r : path~String, fs~Fs, term~Term, r~Io Unit
    do
        res <- files.open (string.bytes path) fs
        match res
            Ok f  ->
                do
                    files.close f
                    terminal.print_line ("open " ++ path ++ ": ok") term
            Err e -> terminal.print_line ("open " ++ path ++ ": " ++ files.describe e) term

fn create path fs term -> r : path~String, fs~Fs, term~Term, r~Io Unit
    do
        res <- files.create (string.bytes path) fs
        match res
            Ok f  ->
                do
                    files.close f
                    terminal.print_line ("create " ++ path ++ ": ok") term
            Err e -> terminal.print_line ("create " ++ path ++ ": " ++ files.describe e) term

# `files.within dir fs`, then `read what path` in the `Fs` it gives.
fn read_within what dir path fs term -> r : what~String, dir~String, path~String, fs~Fs, term~Term, r~Io Unit
    do
        res <- files.within (string.bytes dir) fs
        match res
            Ok inner -> read what path inner term
            Err e    -> terminal.print_line (what ++ ": " ++ files.describe e) term

fn setup -> s : s~String
    "rm -rf links.tmp && mkdir -p links.tmp/root/sub links.tmp/outside"
        ++ " && echo secret > links.tmp/outside/secret.txt"
        ++ " && echo inside > links.tmp/root/sub/inside.txt"
        ++ " && ln -s ../outside links.tmp/root/relative"
        ++ " && ln -s \"$PWD/links.tmp/outside\" links.tmp/root/absolute"
        ++ " && ln -s \"$PWD/links.tmp/root/../outside\" links.tmp/root/through"
        ++ " && ln -s ../../outside links.tmp/root/sub/nested"
        ++ " && ln -s sub/../../outside links.tmp/root/dotdot"
        ++ " && ln -s relative links.tmp/root/chain"
        ++ " && ln -s ../outside/made.txt links.tmp/root/dangling"
        ++ " && ln -s loop links.tmp/root/loop"
        ++ " && ln -s sub links.tmp/root/to_sub"
        ++ " && ln -s sub/inside.txt links.tmp/root/to_file"
        ++ " && ln -s ../sub/./inside.txt links.tmp/root/sub/up"
        ++ " && ln -s sub/nothing.txt links.tmp/root/to_new"
        ++ " && ln -s \"$PWD/links.tmp/root/sub\" links.tmp/root/absolute_in"
        ++ " && ln -s root links.tmp/alias"
        ++ " && ln -s \"$PWD/links.tmp/alias/sub/inside.txt\" links.tmp/root/around"

# Each operation in `root`, confined to `links.tmp/root`.
fn checks root fs term -> r : root~Fs, fs~Fs, term~Term, r~Io Unit
    do
        # Leaving the directory: refused.
        read "relative" "relative/secret.txt" root term
        read "absolute" "absolute/secret.txt" root term
        read "through" "through/secret.txt" root term
        read "nested" "sub/nested/secret.txt" root term
        read "dotdot" "dotdot/secret.txt" root term
        read "chain" "chain/secret.txt" root term
        read "loop" "loop" root term
        open "relative/secret.txt" root term
        create "relative/made.txt" root term
        create "dangling" root term
        report "write dangling" (files.write b"dangling" b"x" root) term
        report "list relative" (files.list b"relative" root) term
        report "create_dirs relative/new" (files.create_dirs b"relative/new" root) term
        report "create_dirs sub/nested/new" (files.create_dirs b"sub/nested/new" root) term
        read_within "within relative" "relative" "secret.txt" root term
        read_within "within .." ".." "outside/secret.txt" root term
        read_within "within missing" "missing" "x" root term
        read "a path with .." "sub/../to_file" root term
        # Nothing was made outside it.
        report "outside/made.txt" (files.read b"links.tmp/outside/made.txt" fs) term
        report "outside/new" (files.list b"links.tmp/outside/new" fs) term
        # Staying inside: followed.
        read "to_sub" "to_sub/inside.txt" root term
        read "to_file" "to_file" root term
        read "up" "sub/up" root term
        read "absolute_in" "absolute_in/inside.txt" root term
        read "around" "around" root term
        read_within "within to_sub" "to_sub" "inside.txt" root term
        report "list to_sub" (files.list b"to_sub" root) term
        report "write to_new" (files.write b"to_new" b"new" root) term
        read "sub/nothing.txt" "sub/nothing.txt" root term
        report "create_dirs to_sub/a/b" (files.create_dirs b"to_sub/a/b" root) term
        report "list sub/a/b" (files.list b"sub/a/b" root) term
        open "to_sub/inside.txt" root term
        create "to_sub/created.txt" root term
        # A directory is opened when `within` runs: one not there yet is an
        # error, and one made since is opened.
        read_within "later, before" "later" "x" root term
        report "create_dirs later" (files.create_dirs b"later" root) term
        report "write later/x" (files.write b"later/x" b"x" root) term
        read_within "later, after" "later" "x" root term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term, fs, proc = p } = sys
        report "setup" (proc.exec b"sh" [b"-c", string.bytes setup] p) term
        opened <- files.within b"links.tmp/root" fs
        match opened
            Ok root -> checks root fs term
            Err e   -> terminal.print_line ("root: " ++ files.describe e) term
        report "cleanup" (proc.exec b"rm" [b"-rf", b"links.tmp"] p) term
        pure Success
