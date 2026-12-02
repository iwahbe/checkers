# run.ck — runs CommonMark's spec examples (spec.json) through std.markdown
# and prints each one whose HTML isn't the spec's, then how many pass.
# `run spec.json N` prints example N whether it passes or not.

module run

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.files
import std.files (Fs)
import std.json (Json, Str, Num, Arr, Obj)
import std.decimal
import std.markdown
import std.list
import std.string
import std.string (debug)

record Example
    number~String
    section~String
    markdown~String
    html~String

fn field fs name -> r : fs~List (String, Json), name~String, r~String
    match fs
        (k, Str s) :: rest -> if k == name then s else field rest name
        (k, Num n) :: rest -> if k == name then decimal.render n else field rest name
        _ :: rest          -> field rest name
        []                 -> ""

fn example v -> r : v~Json, r~Example
    match v
        Obj fs -> Example (field fs "example") (field fs "section") (field fs "markdown") (field fs "html")
        _      -> Example "" "" "" ""

# The examples that fail (or example `only`), printed; how many fail.
fn report es only term -> r : es~List Example, only~String, term~Term, r~Io Nat
    match es
        e :: rest ->
            let got = markdown.to_html (markdown.parse e.markdown)
            let shown = if only == "" then got != e.html else only == e.number
            do
                if shown
                    terminal.print_line (string.concat ["── example ", e.number, " (", e.section, ")\n", e.markdown,
                                                        "--- expected\n", e.html, "--- got\n", got]) term
                else
                    pure ()
                n <- report rest only term
                pure ((if got != e.html then 1 else 0) + n)
        []        -> pure 0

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

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, fs } = sys
    match texts args
        Ok [p, n] -> run p n term fs
        Ok [p]    -> run p "" term fs
        Ok _      -> run "spec.json" "" term fs
        Err b     ->
            do
                terminal.eprint_line ("the argument " ++ debug b ++ " isn't UTF-8") term
                pure (Failure 2)

fn run path only term fs -> code : path~String, only~String, term~Term, fs~Fs, code~Io ExitCode
    do
        read <- files.read (string.bytes path) fs
        match read
            Err e  ->
                do
                    terminal.eprint_line (files.describe e) term
                    pure (Failure 1)
            Ok src ->
                match json.parse src
                    Ok (Arr items) ->
                        do
                            failed <- report (list.map example items) only term
                            let total = list.length items
                            let passed = if total >= failed then total - failed else 0
                            terminal.print_line (debug passed ++ " of " ++ debug total ++ " examples pass") term
                            pure (if failed == 0 then Success else Failure 1)
                    _              ->
                        do
                            terminal.eprint_line (path ++ ": not a JSON array") term
                            pure (Failure 1)
