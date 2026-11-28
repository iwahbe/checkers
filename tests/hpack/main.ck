# Replay HPACK blocks from standard input. Commands and output use ASCII
# hex so duplicate fields, empty strings and arbitrary octets survive.
module main

import std.http.hpack.decoder (Context, Header)
import std.string (debug, format)
import std.array
import lines (Input)
import std.bytes
import std.files (File)
import std.list
import std.system (ExitCode, System)
import std.terminal

let HEX = b"0123456789abcdef"

fn digit c -> r : c~U8, r~Option (n~Nat, n < 16)
    if c >= '0' and c <= '9'
        Some (c - '0')
    else if c >= 'a' and c <= 'f'
        Some (10 + c - 'a')
    else if c >= 'A' and c <= 'F'
        Some (10 + c - 'A')
    else
        None

fn unhex src i acc -> r : src~Bytes, i~Nat, i <= len src, acc~List U8, r~Option Bytes
    decreasing len src - i
    if i == len src
        Some (array.from_list (list.reverse acc))
    else if i + 1 >= len src
        None
    else
        match (digit src[i], digit src[i + 1])
            (Some a, Some b) -> unhex src (i + 2) ((16 * a + b) :: acc)
            _                -> None

fn hex src -> r : src~Bytes, r~Bytes, len r == len src * 2
    array.init (len src * 2) (\i -> hex_at src i)

fn hex_at src i -> r : src~Bytes, i~Nat, i < len src * 2, r~U8
    let b = src[i / 2]
    HEX[if i % 2 == 0 then b / 16 else b % 16]

# A period ends a block. Each field line contains two hex byte strings.
fn output fields -> data : fields~List Header, data~Bytes
    bytes.concat (list.map (\h -> hex h.field.name ++ b" " ++ hex h.field.value ++ b"\n") fields) ++ b".\n"

fn command c line -> r : c~Context, line~Bytes, r~Result (Context, Bytes) String
    if line == b"reset"
        Ok (decoder.initial, b"")
    else if len line == 9 and line[0] == '+'
        match unhex line 1 []
            Some [a, b, d, e] -> Ok (decoder.settings c (((a * 256 + b) * 256 + d) * 256 + e), b"")
            _                 -> Err "invalid table limit"
    else
        match unhex line 0 []
            None     -> Err "expected a hex block, +NNNNNNNN (table limit), or reset"
            Some src ->
                match decoder.decode c src 1048576 1048576
                    Err e -> Err format"HPACK error at byte {e.at}: {debug e.reason}"
                    Ok b  -> Ok (b.context, output b.headers)

partial fn stream c input out -> r : c~Context, input~Input, out~File, r~Result Unit String
    let (line, input) = lines.read input 2097152
    match line
        Err e          -> close input out (Err e)
        Ok None        -> close input out (Ok ())
        Ok (Some data) ->
            match command c data
                Err e            -> close input out (Err e)
                Ok (next, bytes) ->
                    let (status, out) = files.write_bytes bytes out
                    match status
                        Err e -> close input out (Err (files.describe e))
                        Ok () ->
                            let (flushed, out) = files.flush out
                            match flushed
                                Err e -> close input out (Err (files.describe e))
                                Ok () -> stream next input out

fn close input out status -> r : input~Input, out~File, status~Result Unit String, r~Result Unit String
    let Input f _ _ = input
    let a = files.close f
    let b = files.close out
    match (status, a, b)
        (Err e, _, _) -> Err e
        (_, Err e, _) -> Err (files.describe e)
        (_, _, Err e) -> Err (files.describe e)
        _             -> Ok ()

export partial fn main args sys -> code : args~List String, sys~System, code~ExitCode
    if args == []
        match stream decoder.initial (Input (terminal.stdin sys.term) b"" 0) (terminal.stdout sys.term)
            Ok () -> Success
            Err e ->
                terminal.eprint_line e sys.term
                Failure 1
    else
        terminal.eprint_line "usage: hpack-replay < story.hex" sys.term
        Failure 1
