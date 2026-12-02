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

# Prefix the frames already delivered to the result of parsing the rest.
export transparent fn prepend frames s -> out : frames~List Frame, s~Sequence, out~Sequence
    Sequence (frames ++ s.frames) s.end

# Describe the remaining stream in wire order. The base is the absolute
# offset of its first byte, including when a chunk ends mid-frame.
export transparent fn model base src limit -> s : base~Nat, src~Bytes, limit~ReceiveLimit, s~Sequence
    decreasing len src
    if len src == 0
        Sequence [] Clean
    else
        match read src 0 limit
            NeedHeader n    -> Sequence [] (ShortHeader base n)
            NeedPayload h n -> Sequence [] (ShortPayload base h n)
            TooLarge h      -> Sequence [] (SizeError base h)
            Complete f next -> prepend [f] (model (base + next) (bytes.slice src next (len src)) limit)

# Split at a cursor to relate the indexed reader to the suffix model.
export lemma split_at src i : src~Bytes, i~Nat, i <= len src
    ensures bytes.slice src 0 i ++ bytes.slice src i (len src) == src
    proof
        have bytes.slice_join src 0 i (len src)
        have bytes.slice_append b"" src b""

fn advance pre r -> next : pre~Nat, r~Read, next~Read
    match r
        NeedHeader n    -> NeedHeader n
        NeedPayload h n -> NeedPayload h n
        TooLarge h      -> TooLarge h
        Complete f next -> Complete f (pre + next)

lemma at_prefix pre src limit : pre~Bytes, src~Bytes, limit~ReceiveLimit
    let wire = pre ++ src
    ensures read wire (len pre) limit == advance (len pre) (read src 0 limit)
    proof
        if len src < 9
            auto
        else
            let h = header src 0
            have header wire (len pre) == h
            if h.length > limit or len src < 9 + h.length
                auto
            else
                let head = bytes.slice src 0 9
                let data = bytes.slice src 9 (9 + h.length)
                let tail = bytes.slice src (9 + h.length) (len src)
                have bytes.slice_join src 0 9 (9 + h.length)
                have split_at src (9 + h.length)
                have bytes.slice_append (pre ++ head) data tail

lemma finish_model pre src limit rev : pre~Bytes, src~Bytes, limit~ReceiveLimit, rev~List Frame
    ensures finish (pre ++ src) (len pre) limit rev == prepend (list.reverse rev) (model (len pre) src limit)
    proof
        decreasing len src
        have at_prefix pre src limit
        have list.append_nil (list.reverse rev)
        if len src == 0
            auto
        else
            match read src 0 limit
                Complete f next ->
                    let head = bytes.slice src 0 next
                    let tail = bytes.slice src next (len src)
                    have split_at src next
                    have finish_model (pre ++ head) tail limit (f :: rev)
                    have list.reverse_cons_append rev f (model (len pre + next) tail limit).frames
                _               -> auto

export lemma model_agreement src limit : src~Bytes, limit~ReceiveLimit
    ensures read_all src limit == model 0 src limit
    proof
        have finish_model b"" src limit []

# Discharge one wire frame before any continuation, including the case
# where the sender set the reserved stream-ID bit.
export lemma model_frame base raw f tail limit : base~Nat, raw~Bytes, len raw == 9, f~Frame, f.header == header raw 0,
                                                 f.header.length <= limit, tail~Bytes, limit~ReceiveLimit
    ensures model base (raw ++ f.payload ++ tail) limit == prepend [f] (model (base + 9 + f.header.length) tail limit)
    proof
        let wire = raw ++ f.payload ++ tail
        have header wire 0 == f.header
        have bytes.slice_append raw f.payload tail
        have bytes.slice_append (raw ++ f.payload) tail b""
        have exact_consumption wire 0 limit
        have read wire 0 limit == Complete f (9 + f.header.length)

export lemma model_size_error base src tail limit : base~Nat, src~Bytes, len src >= 9, tail~Bytes, limit~ReceiveLimit, (header src 0).length > limit
    ensures model base (src ++ tail) limit == Sequence [] (SizeError base (header src 0))
    proof
        have header (src ++ tail) 0 == header src 0
        have reject_oversize (src ++ tail) 0 limit

lemma network_octets a b c d : a~U8, b~U8, c~U8, d~U8
    let n = 16777216 * a + 65536 * b + 256 * c + d
    ensures n / 16777216 == a and n / 65536 % 256 == b and n / 256 % 256 == c and n % 256 == d

lemma canonical_header src at k : src~Bytes, at~Nat, at + 9 <= len src, k~Nat, k < 9
    let h = header src at
    ensures (encode_header h)[k] == (if k == 5 then src[at + k] % 128 else src[at + k])
    proof
        have network_octets 0 src[at] src[at + 1] src[at + 2]
        have network_octets (src[at + 5] % 128) src[at + 6] src[at + 7] src[at + 8]
        match k
            0 -> have h.length / 65536 == src[at]
            1 -> have h.length / 256 % 256 == src[at + 1]
            2 -> have h.length % 256 == src[at + 2]
            3 -> auto
            4 -> auto
            5 -> have h.stream / 16777216 == src[at + 5] % 128
            6 -> have h.stream / 65536 % 256 == src[at + 6]
            7 -> have h.stream / 256 % 256 == src[at + 7]
            _ -> have h.stream % 256 == src[at + 8]

# Re-encoding clears the reserved stream-ID bit. Every other octet in
# the received header and payload survives unchanged.
export lemma write_after_read src at limit f next k : src~Bytes, at~Nat, at <= len src, limit~ReceiveLimit,
                                                      f~Frame, next~Nat, read src at limit == Complete f next, k~Nat, k < len (encode f)
    ensures (encode f)[k] == (if k == 5 then src[at + k] % 128 else src[at + k])
    proof
        if k < 9
            have canonical_header src at k
        else
            have bytes.slice_at src (at + 9) next (k - 9)
