# checkers.ck — `checkers`, the build tool (#586, SPEC §15.1). It passes the
# compiler's commands to `ckc` and has commands of its own: `run`, `fmt`.

module checkers

import std.system (System, ExitCode, Success, Failure)
import std.cown (Sched)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files (Fs)
import std.system (Env, Proc)
import std.env
import std.files
import std.proc
import std.string (debug)
import std.string
import std.bytes
import std.collection.list
import fmt
import lsp
import doc
import tests
import ck.packages
import ck.packages (Caps)
import ck.text (bytes_end_with, natural)

let VERSION = "0.1.0"

let USAGE = string.concat [
    "checkers — the Checkers build tool\n\n",
    "USAGE:\n",
    "    checkers check|build|stage|parse ...             run the compiler, `ckc` (see `ckc --help`)\n",
    "    checkers run [--threads N] [--release] FILE.ck [ARG]...\n",
    "                                                     build the program (kept in .checkers/),\n",
    "                                                     then run it with ARGs on N threads\n",
    "    checkers test [--run REGEX] [--seed N] [--iterations N] [--timeout D] [--verbose] [FILE.ck]...\n",
    "                                                     run the package's tests (see `checkers test --help`)\n",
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
    c == b"check" or c == b"build" or c == b"stage" or c == b"parse"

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
        terminal.ewrite_bytes (b"checkers: could not run `" ++ program ++ b"`: " ++ string.bytes (files.describe e) ++ b"\n") term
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
        a :: rest ->
            if len a > 1 and a[0] == '-' and a[1] == '-'
                a :: with_main rest
            else
                b"main.ck" :: args
        []        -> [b"main.ck"]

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

# `checkers run [--threads N] [--release] FILE.ck [ARG]...` (§15.1): build
# the program with `ckc build` (`flags`: its packages') to an executable
# kept in `.checkers/` beside the file, then run that with the arguments
# after the file. In a package (`package`), the file defaults to `main.ck`.
partial fn run_program args threads release flags package c -> code : args~List Bytes, threads~Option Bytes,
                                                                      release~Bool, flags~List Bytes,
                                                                      package~Bool, c~Caps, code~Io ExitCode
    match args
        b"--threads" :: n :: rest ->
            match natural n
                Some (k, after) if k >= 1 and len after == 0 ->
                    run_program rest (Some n) release flags package c
                _ -> usage_error b"`--threads` needs a number of threads, at least 1" c.term
        [b"--threads"]            -> usage_error b"`--threads` needs a number of threads, at least 1" c.term
        b"--release" :: rest      -> run_program rest threads True flags package c
        a :: rest                 ->
            if bytes_end_with a b".ck"
                build_and_run a rest threads release flags c
            else if len a > 1 and a[0] == '-' and a[1] == '-'
                usage_error (b"`run` has no option `" ++ a ++ b"`") c.term
            else if package
                build_and_run b"main.ck" args threads release flags c
            else
                usage_error b"`run` needs a file" c.term
        []                        ->
            if package
                build_and_run b"main.ck" [] threads release flags c
            else
                usage_error b"`run` needs a file" c.term

fn usage_error msg term -> code : msg~Bytes, term~Term, code~Io ExitCode
    do
        terminal.ewrite_bytes (b"checkers: " ++ msg ++ b"\n\n" ++ string.bytes USAGE ++ b"\n") term
        pure (Failure 2)

# Where `checkers run` keeps the program of `file`: `.checkers/run/dev/NAME`
# (`release/` for a release build) in the file's directory, `NAME` the
# file's name without `.ck`. The directory, then the path.
fn kept_program file release -> r : file~Bytes, release~Bool, r~(Bytes, Bytes)
    let (dir, name) = match last_slash file (len file)
        None   -> (b"", file)
        Some k -> (bytes.slice file 0 (k + 1), bytes.slice file (k + 1) (len file))
    let stem = if bytes_end_with name b".ck" then bytes.slice name 0 (len name - 3) else name
    let kept = dir ++ b".checkers/run/" ++ (if release then b"release" else b"dev")
    (kept, kept ++ b"/" ++ stem)

partial fn build_and_run file args threads release flags c -> code : file~Bytes, args~List Bytes,
                                                                     threads~Option Bytes, release~Bool,
                                                                     flags~List Bytes, c~Caps, code~Io ExitCode
    let (dir, exe) = kept_program file release
    let options = if release then [b"--release"] else []
    do
        made <- files.create_dirs dir c.fs
        match made
            Err x ->
                do
                    terminal.ewrite_bytes (b"checkers: could not create `" ++ dir ++ b"`: " ++ string.bytes (files.describe x) ++ b"\n") c.term
                    pure (Failure 2)
            Ok _  ->
                do
                    built <- compiler ((b"build" :: flags) ++ options ++ [file, b"-o", exe]) c.env c.proc c.term
                    match built
                        Success   ->
                            do
                                let runs = match threads
                                    Some n -> proc.with_env [(b"CHECKERS_THREADS", n)] c.proc
                                    None   -> c.proc
                                ran <- proc.exec exe args runs
                                match ran
                                    Ok n  -> pure (exit_code n)
                                    Err x -> report exe x c.term
                        Failure _ -> pure built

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

# An argument as text, or `Err b` if it, `b`, isn't UTF-8.
fn text b -> r : b~Bytes, r~Result Bytes String
    match string.from_utf8 b
        Some s -> Ok s
        None   -> Err b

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
        b"fmt" :: rest       -> fmt.run rest term fs
        b"doc" :: rest       ->
            match traverse text rest
                Ok text ->
                    do
                        ckc <- ckc_path e
                        doc.run text ckc term fs e p
                Err b   -> not_text b term
        b"site" :: rest      ->
            match traverse text rest
                Ok text ->
                    do
                        ckc <- ckc_path e
                        doc.site text ckc term fs p
                Err b   -> not_text b term
        [b"--version"]       ->
            do
                terminal.print_line ("checkers " ++ VERSION) term
                pure Success
        [b"--help"]          ->
            do
                terminal.print_line USAGE term
                pure Success
        []                   ->
            do
                terminal.print_line USAGE term
                pure Success
        [b"test", b"--help"] ->
            do
                terminal.print_line tests.USAGE term
                pure Success
        b"test" :: rest      ->
            do
                ckc <- ckc_path e
                manifest <- files.read b"checkers.json" fs
                match manifest
                    Err _ -> tests.run rest [] ckc (Caps fs e p term)
                    Ok _  ->
                        do
                            resolved <- packages.resolve (Caps fs e p term)
                            match resolved
                                Err msg ->
                                    do
                                        terminal.eprint_line ("checkers: " ++ msg) term
                                        pure (Failure 1)
                                Ok b    -> tests.run rest (list.map string.bytes (packages.flags b)) ckc (Caps fs e p term)
        b"run" :: rest       ->
            do
                manifest <- files.read b"checkers.json" fs
                match manifest
                    Err _ -> run_program rest None False [] False (Caps fs e p term)
                    Ok _  ->
                        do
                            resolved <- packages.resolve (Caps fs e p term)
                            match resolved
                                Err msg ->
                                    do
                                        terminal.eprint_line ("checkers: " ++ msg) term
                                        pure (Failure 1)
                                Ok b    ->
                                    let flags = list.map string.bytes (packages.flags b)
                                    run_program rest None False flags True (Caps fs e p term)
        c :: rest            ->
            if compiler_command c
                do
                    manifest <- files.read b"checkers.json" fs
                    match manifest
                        Err _ -> compiler args e p term
                        Ok _  -> in_package c rest (Caps fs e p term)
            else
                do
                    terminal.ewrite_bytes (b"checkers: unknown command `" ++ c ++ b"`\n\n" ++ string.bytes USAGE ++ b"\n") term
                    pure (Failure 2)

# An argument of `doc` or `site` that isn't UTF-8.
fn not_text b term -> code : b~Bytes, term~Term, code~Io ExitCode
    do
        terminal.eprint_line ("checkers: the argument " ++ debug b ++ " isn't UTF-8") term
        pure (Failure 2)
