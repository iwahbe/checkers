# wc.ck — count lines, words and bytes, like `wc`. First CLI target (M2).
#
#   wc               counts stdin
#   wc FILE...       counts each file; exits with Failure 1 if any can't be read
#
# Effects are actions (SPEC §8), joined in `do` blocks, and they need
# capabilities: `fs` and `term` are authorities, used as often as needed.
# Input is read a block at a time, so any size can be counted.

module wc

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files
import std.files (Fs, File, IoError)
import std.string (format)
import std.string

record Counts
    lines~Nat
    words~Nat
    bytes~Nat

# Pure, and its postcondition is checked: every byte is counted exactly once.
fn count src -> c : src~Bytes, c~Counts, c.bytes == len src
    count_from src 0 False (Counts 0 0 0)

fn count_from src i in_word acc -> c : src~Bytes, i~Nat, i <= len src, in_word~Bool, acc~Counts,
                                       c~Counts, c.bytes == acc.bytes + (len src - i)
    decreasing len src - i
    if i == len src
        acc
    else
        let b = src[i]
        let space = is_space b
        let lines = if b == '\n' then acc.lines + 1 else acc.lines
        let words = if not space and not in_word then acc.words + 1 else acc.words
        count_from src (i + 1) (not space) (Counts lines words (acc.bytes + 1))

fn is_space b : b~U8
    b == ' ' or b == '\n' or b == '\t' or b == '\r'

# Whether the input so far ends inside a word, after `src`.
fn ends_in_word src in_word : src~Bytes, in_word~Bool
    if len src == 0 then in_word else not (is_space src[len src - 1])

let BLOCK = 65536

# Count the rest of `f`, a block at a time, from the counts so far.
partial fn count_file f in_word acc -> r : f~File, in_word~Bool, acc~Counts, r~Io (Result IoError Counts)
    do
        (block, f) <- files.read_some BLOCK f
        match block
            Ok b  ->
                if len b == 0
                    do
                        files.close f
                        pure (Ok acc)
                else
                    count_file f (ends_in_word b in_word) (count_from b 0 in_word acc)
            Err e ->
                do
                    files.close f
                    pure (Err e)

# A line of the report: the counts, then the file's name, as its bytes.
fn render c name -> s : c~Counts, name~Bytes, s~Bytes
    string.bytes (format"{c.lines} {c.words} {c.bytes} ") ++ name ++ b"\n"

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { fs, term } = sys
    match args
        []    ->
            do
                input <- terminal.stdin term
                counted <- count_file input False (Counts 0 0 0)
                match counted
                    Ok c  ->
                        do
                            terminal.write_bytes (render c b"") term
                            pure Success
                    Err e ->
                        do
                            terminal.eprint_line ("wc: " ++ files.describe e) term
                            pure (Failure 1)
        paths ->
            report paths Success fs term

partial fn report paths status fs term -> code : paths~List Bytes, status~ExitCode,
                                                 fs~Fs, term~Term, code~Io ExitCode
    match paths
        []           -> pure status
        path :: rest ->
            do
                counted <- try_count path fs
                match counted
                    Ok c  ->
                        do
                            terminal.write_bytes (render c path) term
                            report rest status fs term
                    Err e ->
                        do
                            terminal.ewrite_bytes (b"wc: " ++ path ++ b": " ++ string.bytes (files.describe e) ++ b"\n") term
                            report rest (Failure 1) fs term

partial fn try_count path fs -> r : path~Bytes, fs~Fs, r~Io (Result IoError Counts)
    do
        opened <- files.open path fs
        match opened
            Ok f  -> count_file f False (Counts 0 0 0)
            Err e -> pure (Err e)

# Counting a file a block at a time gives what counting its bytes at once
# does. A test may take capabilities (SPEC §17): its file system is a
# directory of its own, made for each case.
test counts_a_file fs text -> r : fs~Fs, text~Bytes, r~Io (ok~Bool, ok)
    do
        _ <- files.write b"input" text fs
        counted <- try_count b"input" fs
        match counted
            Ok c  -> pure (c == count text)
            Err _ -> pure False

lemma count_sample_text
    ensures count b"hello world\nbye\n" == Counts 2 3 16
lemma count_empty_input
    ensures count b"" == Counts 0 0 0
lemma render_report_line
    ensures render (Counts 1 2 3) b"f.txt" == b"1 2 3 f.txt\n"
lemma ends_inside_word
    ensures ends_in_word b"ab" False
lemma ends_after_space
    ensures not (ends_in_word b"ab " True)
lemma empty_block_keeps_state
    ensures ends_in_word b"" True
