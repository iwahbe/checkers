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
import fmt
import lsp
import doc
import ck.packages (Caps)
import ck.text (ends_with)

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

fn compiler_command c : c~String
    c == "check" or c == "run" or c == "build" or c == "stage" or c == "parse"

fn exit_code n -> c : n~Nat, c~ExitCode
    if n == 0 then Success else if n < 256 then Failure n else Failure 1

# The position of the last `/` before `i` in `b`.
fn last_slash b i -> r : b~Bytes, i~Nat, i <= len b, r~Option (k~Nat, k < len b)
    decreasing i
    if i == 0 then None else if b[i - 1] == '/' then Some (i - 1) else last_slash b (i - 1)

# `ckc` in the directory of the running program.
fn beside exe -> r : exe~Option String, r~Option String
    match exe
        None      -> None
        Some path ->
            let b = string.bytes path
            match last_slash b (len b)
                None   -> None
                Some k ->
                    match string.from_utf8 (bytes.slice b 0 (k + 1))
                        Some dir -> Some (dir ++ "ckc")
                        None     -> None

fn report program e term -> code : program~String, e~files.IoError, term~Term, code~Io ExitCode
    do
        terminal.eprint_line ("checkers: could not run `" ++ program ++ "`: " ++ files.describe e) term
        pure (Failure 2)

partial fn compiler args e p term -> code : args~List String, e~Env, p~Proc, term~Term, code~Io ExitCode
    let on_path = do
        ran <- proc.exec "ckc" args p
        match ran
            Ok n  -> pure (exit_code n)
            Err x -> report "ckc" x term
    do
        ckc <- env.get "CKC" e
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

partial fn names_file args -> r : args~List String, r~Bool
    match args
        []        -> False
        a :: rest -> ends_with a ".ck" or names_file rest

# `main.ck` after the options before a file, the compiler's: one it
# doesn't take is its usage error.
partial fn with_main args -> r : args~List String, r~List String
    match args
        "--threads" :: n :: rest -> "--threads" :: n :: with_main rest
        a :: rest                ->
            let b = string.bytes a
            if len b > 1 and b[0] == '-' and b[1] == '-'
                a :: with_main rest
            else
                "main.ck" :: args
        []                       -> ["main.ck"]

# A compiler command in a package's directory (#608): resolve its
# dependencies, then tell `ckc` about them.
partial fn in_package command rest c -> code : command~String, rest~List String, c~Caps, code~Io ExitCode
    do
        resolved <- packages.resolve c
        match resolved
            Err msg ->
                do
                    terminal.eprint_line ("checkers: " ++ msg) c.term
                    pure (Failure 1)
            Ok b    ->
                let given = if names_file rest then rest else with_main rest
                compiler (command :: packages.flags b ++ given) c.env c.proc c.term

# The compiler for the language server: CKC, else next to `checkers`, else
# `ckc` on PATH.
fn ckc_path e -> r : e~Env, r~Io String
    do
        ckc <- env.get "CKC" e
        match ckc
            Some c -> pure c
            None   ->
                do
                    exe <- env.executable e
                    match beside exe
                        Some c -> pure c
                        None   -> pure "ckc"

# `checkers lsp`: in a package's directory, checks get its dependencies.
partial fn language_server c sched -> code : c~Caps, sched~Sched, code~Io ExitCode
    do
        manifest <- files.read "checkers.json" c.fs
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
    match texts args
        Ok ["lsp"] -> language_server (Caps fs e p term) sched
        Ok text    -> command text term fs e p
        Err b      ->
            do
                terminal.eprint_line ("checkers: the argument " ++ debug b ++ " isn't UTF-8") term
                pure (Failure 2)

partial fn command args term fs e p -> code : args~List String, term~Term, fs~Fs, e~Env, p~Proc, code~Io ExitCode
    match args
        "fmt" :: rest  -> fmt.run rest term fs
        "doc" :: rest  ->
            do
                ckc <- ckc_path e
                doc.run rest ckc term fs e p
        "site" :: rest ->
            do
                ckc <- ckc_path e
                doc.site rest ckc term fs p
        ["--version"]  ->
            do
                terminal.print_line ("checkers " ++ VERSION) term
                pure Success
        ["--help"]     ->
            do
                terminal.print_line USAGE term
                pure Success
        []             ->
            do
                terminal.print_line USAGE term
                pure Success
        c :: rest      ->
            if compiler_command c
                do
                    manifest <- files.read "checkers.json" fs
                    match manifest
                        Err _ -> compiler args e p term
                        Ok _  -> in_package c rest (Caps fs e p term)
            else
                do
                    terminal.eprint_line ("checkers: unknown command `" ++ c ++ "`\n\n" ++ USAGE) term
                    pure (Failure 2)
