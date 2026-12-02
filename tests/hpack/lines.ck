# Bounded ASCII lines for the corpus CLI. Only the unfinished line plus
# one chunk is buffered. A final line need not end in a newline.
module lines

import std.bytes
import std.files (File)
import std.list

export record Input
    file~File
    buffer~Bytes
    offset~Nat, offset <= len buffer

fn newline src i -> end : src~Bytes, i~Nat, i <= len src, end~Nat, i <= end, end <= len src
    decreasing len src - i
    if i < len src and src[i] != '\n' then newline src (i + 1) else i

export partial fn read input limit -> r : input~Input, limit~Nat, r~(Result (Option Bytes) String, Input)
    collect input limit []

partial fn collect input remaining rev -> r : input~Input, remaining~Nat, rev~List Bytes,
                                              r~(Result (Option Bytes) String, Input)
    let Input f buf start = input
    let end = newline buf start
    let n = end - start
    if n > remaining
        (Err "input line exceeds the replay limit", Input f buf end)
    else
        let parts = if n == 0 then rev else bytes.slice buf start end :: rev
        if end < len buf
            (Ok (Some (bytes.concat (list.reverse parts))), Input f buf (end + 1))
        else
            let (chunk, f) = files.read_some 16384 f
            match chunk
                Err e -> (Err (files.describe e), Input f b"" 0)
                Ok b  ->
                    let next = Input f b 0
                    if len b > 0
                        collect next (remaining - n) parts
                    else if parts == []
                        (Ok None, next)
                    else
                        (Ok (Some (bytes.concat (list.reverse parts))), next)
