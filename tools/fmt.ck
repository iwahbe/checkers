# fmt.ck — `checkers fmt` (SPEC §15.4): format files in place, check that
# they are formatted, or format standard input.

module fmt

import std.system (ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.files (Fs, Entry)
import std.string
import std.bytes
import ck.format as formatter
import ck.syntax (SyntaxError)
import ck.text (ends_with, hidden, join_path)

export let USAGE = string.concat [
    "usage: checkers fmt [--check] [PATH]...\n",
    "       checkers fmt -\n\n",
    "Formats each .ck file under each PATH (default: the current directory) in place.\n",
    "--check changes nothing: it lists the files that would change, and fails if\n",
    "there are any. `-` formats standard input to standard output."]

# The `.ck` files under `path`: itself, if it names one.
partial fn ck_files path fs -> r : path~String, fs~Fs, r~Io (List String)
    if ends_with path ".ck"
        pure [path]
    else
        do
            listed <- files.list path fs
            match listed
                Ok es -> entries path es fs
                Err _ -> pure [path]

partial fn entries dir es fs -> r : dir~String, es~List Entry, fs~Fs, r~Io (List String)
    match es
        []        -> pure []
        e :: rest ->
            do
                here <- if e.dir and not (hidden e.name)
                    ck_files (join_path dir e.name) fs
                else if not e.dir and ends_with e.name ".ck"
                    pure [join_path dir e.name]
                else
                    pure []
                others <- entries dir rest fs
                pure (here ++ others)

fn describe where e -> s : where~String, e~SyntaxError, s~String
    string.format"{where}:{e.line}:{e.col + 1}: {e.message}"

# What happened to the files so far.
record Tally
    failed~Bool
    changed~Bool

partial fn each paths verify fs term t -> r : paths~List String, verify~Bool, fs~Fs, term~Term, t~Tally, r~Io Tally
    match paths
        []        -> pure t
        p :: rest ->
            do
                t <- one p verify fs term t
                each rest verify fs term t

partial fn one path verify fs term t -> r : path~String, verify~Bool, fs~Fs, term~Term, t~Tally, r~Io Tally
    do
        read <- files.read path fs
        match read
            Err e  ->
                do
                    terminal.eprint_line (path ++ ": " ++ files.describe e) term
                    pure (Tally True t.changed)
            Ok src ->
                match formatter.format src
                    Err e  ->
                        do
                            terminal.eprint_line (describe path e) term
                            pure (Tally True t.changed)
                    Ok out ->
                        if out == src
                            pure t
                        else if verify
                            do
                                terminal.print_line path term
                                pure (Tally t.failed True)
                        else
                            do
                                written <- files.write path out fs
                                match written
                                    Ok _  -> pure (Tally t.failed True)
                                    Err e ->
                                        do
                                            terminal.eprint_line (path ++ ": " ++ files.describe e) term
                                            pure (Tally True t.changed)

fn stdin term -> code : term~Term, code~Io ExitCode
    do
        read <- terminal.read_all term
        match read
            Err e  ->
                do
                    terminal.eprint_line ("<stdin>: " ++ files.describe e) term
                    pure (Failure 1)
            Ok src ->
                match formatter.format src
                    Ok out ->
                        do
                            terminal.write_bytes out term
                            pure Success
                    Err e  ->
                        do
                            terminal.eprint_line (describe "<stdin>" e) term
                            pure (Failure 1)

partial fn collect paths fs -> r : paths~List String, fs~Fs, r~Io (List String)
    match paths
        []        -> pure []
        p :: rest ->
            do
                here <- ck_files p fs
                others <- collect rest fs
                pure (here ++ others)

# `checkers fmt ARGS`.
export partial fn run args term fs -> code : args~List String, term~Term, fs~Fs, code~Io ExitCode
    match args
        ["-"]              -> stdin term
        ["--help"]         ->
            do
                terminal.print_line USAGE term
                pure Success
        "--check" :: paths -> files_mode paths True term fs
        paths              -> files_mode paths False term fs

# A flag among the paths: in the wrong place.
fn flagged paths : paths~List String
    match paths
        []        -> False
        p :: rest -> p == "-" or p == "--check" or flagged rest

partial fn files_mode paths verify term fs -> code : paths~List String, verify~Bool, term~Term, fs~Fs, code~Io ExitCode
    if flagged paths
        do
            terminal.eprint_line USAGE term
            pure (Failure 2)
    else
        let roots = if paths == [] then ["."] else paths
        do
            found <- collect roots fs
            t <- each found verify fs term (Tally False False)
            pure (if t.failed or (verify and t.changed) then Failure 1 else Success)
