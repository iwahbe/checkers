# HTTP/2 raw frame boundaries, RFC 9113 §4.1–4.2.
module std.http.h2.frame

import std.array
import std.bytes
import std.list

export type Length = n~Nat, n < 16777216
export type StreamId = n~Nat, n < 2147483648
export type ReceiveLimit = n~Length, n >= 16384

export record Header
    length~Length
    kind~U8
    flags~U8
    stream~StreamId

export record Frame
    header~Header
    payload~Bytes, len payload == header.length

# Read the fixed header without inspecting or interpreting any payload.
export transparent fn header src at -> h : src~Bytes, at~Nat, at + 9 <= len src, h~Header
    let length = 65536 * src[at] + 256 * src[at + 1] + src[at + 2]
    let stream = 16777216 * (src[at + 5] % 128) + 65536 * src[at + 6] + 256 * src[at + 7] + src[at + 8]
    Header length src[at + 3] src[at + 4] stream

# An incomplete result reports the additional octets needed for that stage.
export enum Read
    NeedHeader missing    : missing~Nat, 0 < missing, missing <= 9
    NeedPayload h missing : h~Header, missing~Nat, 0 < missing, missing <= h.length
    TooLarge h            : h~Header
    Complete f next       : f~Frame, next~Nat

export transparent fn agrees src at limit r -> ok : src~Bytes, at~Nat, at <= len src, limit~ReceiveLimit, r~Read, ok~Bool
    match r
        NeedHeader n    -> len src < at + 9 and len src + n == at + 9
        TooLarge h      -> at + 9 <= len src and h == header src at and h.length > limit
        NeedPayload h n -> at + 9 <= len src and h == header src at and h.length <= limit and len src + n == at + 9 + h.length
        Complete f next -> next == at + 9 + f.header.length and next <= len src and f.header == header src at and f.header.length <= limit and f.payload == bytes.slice src (at + 9) next

# A caller may advance to next without copying or consuming the suffix.
export fn read src at limit -> r : src~Bytes, at~Nat, at <= len src, limit~ReceiveLimit, r~Read, agrees src at limit r
    if len src < at + 9
        NeedHeader (at + 9 - len src)
    else
        let h = header src at
        let end = at + 9 + h.length
        if h.length > limit then TooLarge h else if end > len src then NeedPayload h (end - len src) else Complete (Frame h (bytes.slice src (at + 9) end)) end

# Size rejection is independent of how much payload has already arrived.
export lemma reject_oversize src at limit : src~Bytes, at~Nat, at + 9 <= len src, limit~ReceiveLimit, (header src at).length > limit
    ensures read src at limit == TooLarge (header src at)

# A buffer spanning the declared payload yields exactly that frame.
export lemma exact_consumption src at limit : src~Bytes, at~Nat, at + 9 <= len src, limit~ReceiveLimit,
                                              (header src at).length <= limit, at + 9 + (header src at).length <= len src
    let h = header src at
    let next = at + 9 + h.length
    ensures read src at limit == Complete (Frame h (bytes.slice src (at + 9) next)) next

fn byte x -> b : x~U8, b~Bytes, len b == 1, b[0] == x
    have array.from_list_cons x [] 0
    array.from_list [x]

# Big-endian fields on the wire. Senders clear the reserved stream-ID bit.
export transparent fn encode_header h -> b : h~Header, b~Bytes, len b == 9
    let n = h.length
    let s = h.stream
    byte (n / 65536) ++ byte (n / 256 % 256) ++ byte (n % 256) ++ byte h.kind ++ byte h.flags ++ byte (s / 16777216) ++ byte (s / 65536 % 256) ++ byte (s / 256 % 256) ++ byte (s % 256)

export transparent fn encode f -> b : f~Frame, b~Bytes, len b == 9 + f.header.length
    encode_header f.header ++ f.payload

export lemma header_after_write pre h post : pre~Bytes, h~Header, post~Bytes
    let b = pre ++ encode_header h ++ post
    ensures header b (len pre) == h
    proof
        have b[len pre + 0] == h.length / 65536
        have b[len pre + 1] == h.length / 256 % 256
        have b[len pre + 2] == h.length % 256
        have b[len pre + 3] == h.kind
        have b[len pre + 4] == h.flags
        have b[len pre + 5] == h.stream / 16777216
        have b[len pre + 6] == h.stream / 65536 % 256
        have b[len pre + 7] == h.stream / 256 % 256
        have b[len pre + 8] == h.stream % 256
        have h.stream / 16777216 < 128
        have h.length == 65536 * (h.length / 65536) + 256 * (h.length / 256 % 256) + h.length % 256
        have h.stream == 16777216 * (h.stream / 16777216) + 65536 * (h.stream / 65536 % 256) + 256 * (h.stream / 256 % 256) + h.stream % 256

export lemma read_after_write pre f post limit : pre~Bytes, f~Frame, post~Bytes, limit~ReceiveLimit, f.header.length <= limit
    let b = pre ++ encode f ++ post
    ensures read b (len pre) limit == Complete f (len pre + 9 + f.header.length)
    proof
        have header_after_write pre f.header (f.payload ++ post)
        have bytes.slice_append (pre ++ encode_header f.header) f.payload post

# The terminal position is the absolute start of the first unfinished or
# oversized frame. The caller keeps every frame completed before it.
export enum End
    Clean
    ShortHeader at missing    : at~Nat, missing~Nat, 0 < missing, missing < 9
    ShortPayload at h missing : at~Nat, h~Header, missing~Nat, 0 < missing, missing <= h.length
    SizeError at h            : at~Nat, h~Header

export transparent fn terminal src limit e -> ok : src~Bytes, limit~ReceiveLimit, e~End, ok~Bool
    match e
        Clean               -> True
        ShortHeader at n    -> at < len src and len src + n == at + 9
        ShortPayload at h n -> at + 9 <= len src and h == header src at and h.length <= limit and len src + n == at + 9 + h.length
        SizeError at h      -> at + 9 <= len src and h == header src at and h.length > limit

export record Sequence
    frames~List Frame
    end~End

# Interpret the current buffer as final input. This is the whole-buffer
# reference for the incremental reader.
export fn read_all src limit -> s : src~Bytes, limit~ReceiveLimit, s~Sequence, terminal src limit s.end
    finish src 0 limit []

fn finish src at limit rev -> s : src~Bytes, at~Nat, at <= len src, limit~ReceiveLimit, rev~List Frame, s~Sequence, terminal src limit s.end
    decreasing len src - at
    if at == len src
        Sequence (list.reverse rev) Clean
    else
        match read src at limit
            NeedHeader n    -> Sequence (list.reverse rev) (ShortHeader at n)
            NeedPayload h n -> Sequence (list.reverse rev) (ShortPayload at h n)
            TooLarge h      -> Sequence (list.reverse rev) (SizeError at h)
            Complete f next -> finish src next limit (f :: rev)
