# copy.ck — copy a file exactly, a block at a time. Shows resources (SPEC
# §8.4): an open `File` is linear, every action threads it with `<-`, and
# forgetting to close one is a compile error.

module copy

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.files (Fs, File, IoError)
import std.string (debug, from_utf8)

# `partial` because it calls `copy_blocks`, which reads until end of file.
export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { fs, term } = sys
    match args
        [s, d] ->
            match (from_utf8 s, from_utf8 d)
                (Some src, Some dst) -> copy src dst fs term
                (None, _)            -> not_text s term
                (_, None)            -> not_text d term
        _      ->
            do
                terminal.eprint_line "usage: copy SRC DST" term
                pure (Failure 2)

fn not_text arg term -> code : arg~Bytes, term~Term, code~Io ExitCode
    do
        terminal.eprint_line ("copy: the argument " ++ debug arg ++ " isn't UTF-8") term
        pure (Failure 2)

partial fn copy src dst fs term -> code : src~String, dst~String, fs~Fs, term~Term, code~Io ExitCode
    do
        opened <- files.open src fs
        created <- files.create dst fs
        match (opened, created)
            (Ok input, Ok output) ->
                do
                    copied <- copy_blocks src input dst output
                    match copied
                        Ok _          -> pure Success
                        Err (path, e) -> fail path e term
            (Ok input, Err e)     ->
                do
                    files.close input               # must close what was opened
                    fail dst e term
            (Err e, Ok output)    ->
                do
                    files.close output
                    fail src e term
            (Err e, Err _)        -> fail src e term

# How much to read at a time.
let BLOCK = 65536

# Both files are consumed on every path: each is read or written, and finally
# closed. Both are held across each line: `Io`'s `bind` runs the rest of the
# block exactly once.
# An error comes with the path of the file it happened to.
partial fn copy_blocks src input dst output -> r : src~String, input~File, dst~String, output~File,
                                                   r~Io (Result (String, IoError) Unit)
    do
        (block, input) <- files.read_some BLOCK input
        match block
            Ok b  ->
                if len b == 0
                    do
                        files.close input
                        # Closing writes out the last of the copy: it can fail too.
                        closed <- files.close output
                        match closed
                            Ok _  -> pure (Ok ())
                            Err e -> pure (Err (dst, e))
                else
                    do
                        (written, output) <- files.write_bytes b output
                        match written
                            Ok _  -> copy_blocks src input dst output
                            Err e ->
                                do
                                    files.close input
                                    files.close output
                                    pure (Err (dst, e))
            Err e ->
                do
                    files.close input
                    files.close output
                    pure (Err (src, e))

fn fail path e term -> code : path~String, e~IoError, term~Term, code~Io ExitCode
    do
        terminal.eprint_line ("copy: " ++ path ++ ": " ++ files.describe e) term
        pure (Failure 1)
