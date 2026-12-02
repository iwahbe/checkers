# checkers.ck — `checkers`, the build tool (#586, SPEC §15.1). It passes the
# compiler's commands to `ckc` and has commands of its own: `fmt`.

module checkers

import std.system (System, ExitCode)
import std.cown (Sched)
import std.io (Io)
import std.terminal (Term)
import std.files (Fs)
import std.system (Env, Proc)
import std.env
import std.files
import std.proc
import std.string (debug)
import std.string
import std.bytes
import std.list
import fmt
import lsp
import doc
import ck.packages (Caps)
import ck.text (bytes_end_with, eprint_bytes)

let VERSION = "0.1.0"

let USAGE = string.concat [
    "checkers — the Checkers build tool\n\n",
    "USAGE:\n",
    "    checkers check|run|build|stage|parse ...         run the compiler, `ckc` (see `ckc --help`)\n",
    "    checkers fmt [--check] [PATH]...                 format .ck files (see `checkers fmt --help`)\n",
    "    checkers fmt -                                   format standard input\n",
    "    checkers lsp                                     the language server, on standard input and output\n",
    "    checkers doc DIR -o OUT                          a package's documentation, as Markdown and HTML\n",
    "    checkers site SRC -o OUT                         the site: Markdown pages, as Markdown and HTML\n",
    "    checkers --version\n\n",
    "In a directory with checkers.json, the compiler commands first fetch the package's\n",
    "dependencies and update checkers.lock; the file defaults to main.ck.\n",
    "`ckc` is found through CKC, else next to `checkers`, else on PATH."]

fn compiler_command c : c~Bytes
    c == b"check" or c == b"run" or c == b"build" or c == b"stage" or c == b"parse"

fn exit_code n -> c : n~Nat, c~ExitCode
    if n == 0 then Success else if n < 256 then Failure n else Failure 1

# The position of the last `/` before `i` in `b`.
fn last_slash b i -> r : b~Bytes, i~Nat, i <= len b, r~Option (k~Nat, k < len b)
    decreasing i
    if i == 0 then None else if b[i - 1] == '/' then Some (i - 1) else last_slash b (i - 1)

# `ckc` in the directory of the running program, whose path is `exe`.
fn beside exe -> r : exe~Option Bytes, r~Option Bytes
    match exe
        None      -> None
        Some path ->
            match last_slash path (len path)
                None   -> None
                Some k -> Some (bytes.slice path 0 (k + 1) ++ b"ckc")

fn report program e term -> code : program~Bytes, e~files.IoError, term~Term, code~Io ExitCode
    do
        eprint_bytes (b"checkers: could not run `" ++ program ++ b"`: " ++ string.bytes (files.describe e)) term
        pure (Failure 2)

# Run `ckc` with `args`, each passed on as its bytes are.
partial fn compiler args e p term -> code : args~List Bytes, e~Env, p~Proc, term~Term, code~Io ExitCode
    let on_path = do
        ran <- proc.exec b"ckc" args p
        match ran
            Ok n  -> pure (exit_code n)
            Err x -> report b"ckc" x term
    do
        ckc <- env.get b"CKC" e
        match ckc
            Some c ->
                do
                    ran <- proc.exec c args p
                    match ran
                        Ok n  -> pure (exit_code n)
                        Err x -> report c x term
            None   ->
                do
                    exe <- env.executable e
                    match beside exe
                        None   -> on_path
                        Some c ->
                            do
                                ran <- proc.exec c args p
                                match ran
                                    Ok n  -> pure (exit_code n)
                                    Err _ -> on_path

partial fn names_file args -> r : args~List Bytes, r~Bool
    match args
        []        -> False
        a :: rest -> bytes_end_with a b".ck" or names_file rest

# `main.ck` after the options before a file, the compiler's: one it
# doesn't take is its usage error.
partial fn with_main args -> r : args~List Bytes, r~List Bytes
    match args
        b"--threads" :: n :: rest -> b"--threads" :: n :: with_main rest
        a :: rest                 ->
            if len a > 1 and a[0] == '-' and a[1] == '-'
                a :: with_main rest
            else
                b"main.ck" :: args
        []                        -> [b"main.ck"]

# A compiler command in a package's directory (#608): resolve its
# dependencies, then tell `ckc` about them.
partial fn in_package command rest c -> code : command~Bytes, rest~List Bytes, c~Caps, code~Io ExitCode
    do
        resolved <- packages.resolve c
        match resolved
            Err msg ->
                do
                    terminal.eprint_line ("checkers: " ++ msg) c.term
                    pure (Failure 1)
            Ok b    ->
                let given = if names_file rest then rest else with_main rest
                compiler (command :: list.map string.bytes (packages.flags b) ++ given) c.env c.proc c.term

# The compiler for the language server: CKC, else next to `checkers`, else
# `ckc` on PATH.
fn ckc_path e -> r : e~Env, r~Io Bytes
    do
        ckc <- env.get b"CKC" e
        match ckc
            Some c -> pure c
            None   ->
                do
                    exe <- env.executable e
                    match beside exe
                        Some c -> pure c
                        None   -> pure b"ckc"

# `checkers lsp`: in a package's directory, checks get its dependencies.
partial fn language_server c sched -> code : c~Caps, sched~Sched, code~Io ExitCode
    do
        manifest <- files.read b"checkers.json" c.fs
        flags <- match manifest
            Err _ -> pure []
            Ok _  ->
                do
                    resolved <- packages.resolve c
                    match resolved
                        Ok b  -> pure (packages.flags b)
                        Err _ -> pure []
        ckc <- ckc_path c.env
        lsp.run ckc flags c.term c.fs c.proc sched

# Each argument as text, or `Err b` with the first, `b`, that isn't UTF-8.
fn texts args -> r : args~List Bytes, r~Result Bytes (List String)
    match args
        []        -> Ok []
        b :: rest ->
            match string.from_utf8 b
                None   -> Err b
                Some s ->
                    match texts rest
                        Ok ss -> Ok (s :: ss)
                        Err e -> Err e

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, fs, env = e, proc = p, sched } = sys
    match args
        [b"lsp"] -> language_server (Caps fs e p term) sched
        _        -> command args term fs e p

# The arguments are bytes, as the operating system gave them: the compiler's
# and the formatter's are passed on as they are; `doc` and `site` write their
# paths into pages, so theirs must be text.
partial fn command args term fs e p -> code : args~List Bytes, term~Term, fs~Fs, e~Env, p~Proc, code~Io ExitCode
    match args
        b"fmt" :: rest  -> fmt.run rest term fs
        b"doc" :: rest  ->
            match texts rest
                Ok text ->
                    do
                        ckc <- ckc_path e
                        doc.run text ckc term fs e p
                Err b   -> not_text b term
        b"site" :: rest ->
            match texts rest
                Ok text ->
                    do
                        ckc <- ckc_path e
                        doc.site text ckc term fs p
                Err b   -> not_text b term
        [b"--version"]  ->
            do
                terminal.print_line ("checkers " ++ VERSION) term
                pure Success
        [b"--help"]     ->
            do
                terminal.print_line USAGE term
                pure Success
        []              ->
            do
                terminal.print_line USAGE term
                pure Success
        c :: rest       ->
            if compiler_command c
                do
                    manifest <- files.read b"checkers.json" fs
                    match manifest
                        Err _ -> compiler args e p term
                        Ok _  -> in_package c rest (Caps fs e p term)
            else
                do
                    eprint_bytes (b"checkers: unknown command `" ++ c ++ b"`\n\n" ++ string.bytes USAGE) term
                    pure (Failure 2)

# An argument of `doc` or `site` that isn't UTF-8.
fn not_text b term -> code : b~Bytes, term~Term, code~Io ExitCode
    do
        terminal.eprint_line ("checkers: the argument " ++ debug b ++ " isn't UTF-8") term
        pure (Failure 2)
