module files_test

# File operations (§8.3, §8.4, §13.4).

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.files (Fs, File, IoError)
import std.string (debug)

partial fn print_lines f term -> u : f~File, term~Term, u~Io Unit
    do
        (line, f) <- files.read_line f
        match line
            Ok None     -> report (files.close f) term
            Ok (Some l) ->
                do
                    terminal.print_line ("> " ++ debug l) term
                    print_lines f term
            Err e       ->
                do
                    terminal.print_line ("error: " ++ files.describe e) term
                    report (files.close f) term

# Reading in an `Fs` confined to `data`: inside it, and above it.
fn read_data data term -> u : data~Fs, term~Term, u~Io Unit
    do
        one <- files.read b"one.txt" data
        match one
            Ok b  -> terminal.print_line (debug b) term
            Err e -> terminal.print_line (files.describe e) term
        outside <- files.read b"../wc_stdin.in" data
        match outside
            Ok b  -> terminal.print_line (debug b) term
            Err e -> terminal.print_line (files.describe e) term

fn report act term -> u : act~own (Io (Result IoError Unit)), term~Term, u~Io Unit
    do
        r <- act
        match r
            Ok _  -> terminal.print_line "ok" term
            Err e -> terminal.print_line ("error: " ++ files.describe e) term

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { fs, term } = sys
        created <- files.create b"lines.tmp" fs
        match created
            Ok out ->
                do
                    (_, out) <- files.write_line "alpha" out
                    (_, out) <- files.write_line "beta" out
                    report (files.close out) term
            Err e  -> terminal.print_line (files.describe e) term
        opened <- files.open b"lines.tmp" fs
        match opened
            Ok f  -> print_lines f term
            Err e -> terminal.print_line (files.describe e) term
        report (files.write b"whole.tmp" b"bytes!" fs) term
        whole <- files.read b"whole.tmp" fs
        match whole
            Ok b  -> terminal.print_line (debug b) term
            Err e -> terminal.print_line (files.describe e) term
        opened <- files.within b"data" fs
        match opened
            Ok data -> read_data data term
            Err e   -> terminal.print_line (files.describe e) term
        opened <- files.within b"missing" fs
        match opened
            Ok _  -> terminal.print_line "missing: opened" term
            Err e -> terminal.print_line ("missing: " ++ files.describe e) term
        pure Success
