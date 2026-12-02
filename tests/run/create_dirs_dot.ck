module create_dirs_dot

# `create_dirs` creates missing parents whatever `.` components the path has,
# as `mkdir -p` does (issue #6).

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.files (Fs, IoError)
import std.proc

fn report what act term -> u : what~String, act~Io (Result IoError Unit), term~Term, u~Io Unit
    do
        r <- act
        match r
            Ok _  -> terminal.print_line (what ++ ": ok") term
            Err e -> terminal.print_line (what ++ ": " ++ files.describe e) term

fn is_dir path fs -> s : path~String, fs~Fs, s~Io String
    do
        r <- files.list path fs
        match r
            Ok _  -> pure (path ++ ": a directory")
            Err e -> pure (path ++ ": " ++ files.describe e)

export fn main args sys -> code : args~List String, sys~System, code~Io ExitCode
    do
        let System { term, fs, proc = p } = sys
        _ <- proc.exec "rm" ["-rf", "dirs.tmp"] p
        report "dirs.tmp/a/." (files.create_dirs "dirs.tmp/a/." fs) term
        report "dirs.tmp/b/./c" (files.create_dirs "dirs.tmp/b/./c" fs) term
        report "./dirs.tmp/d/e/./." (files.create_dirs "./dirs.tmp/d/e/./." fs) term
        report "dirs.tmp/a/. again" (files.create_dirs "dirs.tmp/a/." fs) term
        report "." (files.create_dirs "." fs) term
        let inside = files.within "dirs.tmp" fs
        report "within: f/." (files.create_dirs "f/." inside) term
        report "within: ../g/." (files.create_dirs "../g/." inside) term
        d <- is_dir "dirs.tmp/a" fs
        terminal.print_line d term
        d <- is_dir "dirs.tmp/b/c" fs
        terminal.print_line d term
        d <- is_dir "dirs.tmp/d/e" fs
        terminal.print_line d term
        d <- is_dir "dirs.tmp/f" fs
        terminal.print_line d term
        d <- is_dir "dirs.tmp/g" fs
        terminal.print_line d term
        _ <- proc.exec "rm" ["-rf", "dirs.tmp"] p
        pure Success
