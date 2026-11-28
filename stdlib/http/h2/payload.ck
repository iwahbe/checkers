# HTTP/2 frame payload layouts (RFC 9113 §6). The caller already has a
# complete raw frame. Connection state, peer role and HPACK are separate.
module std.http.h2.payload

import std.http.h2.frame (Frame, StreamId)
import std.bytes

export enum Code
    ProtocolError
    FrameSizeError

export enum Fault
    Connection code : code~Code
    Stream id code  : id~StreamId, id > 0, code~Code

# The legacy weight on the wire is one less than its effective weight.
export record PriorityInfo
    exclusive~Bool
    dependency~StreamId
    weight~Nat, 1 <= weight, weight <= 256

export record Setting
    id~U16
    value~U32

# Four unsigned network-order octets.
export transparent fn word b i -> n : b~Bytes, i~Nat, i + 4 <= len b, n~U32
    16777216 * b[i] + 65536 * b[i + 1] + 256 * b[i + 2] + b[i + 3]

# The high bit is reserved and is ignored on receipt.
export transparent fn stream_id b i -> n : b~Bytes, i~Nat, i + 4 <= len b, n~StreamId
    word b i % 2147483648

export transparent fn priority b i -> p : b~Bytes, i~Nat, i + 5 <= len b, p~PriorityInfo
    PriorityInfo (b[i] >= 128) (stream_id b i) (1 + b[i + 4])

# An ordered view. Duplicate and unrecognized setting IDs are preserved.
export record Settings
    data~Bytes, len data % 6 == 0

export fn setting_at s i -> v : s~Settings, i~Nat, i < len s.data / 6, v~Setting,
                                v.id == 256 * s.data[6 * i] + s.data[6 * i + 1], v.value == word s.data (6 * i + 2)
    let at = 6 * i
    Setting (256 * s.data[at] + s.data[at + 1]) (word s.data (at + 2))

# RFC §6.1, §6.2 and §6.6 share the same padding layout. offset is
# the start of any fixed fields. first follows those fields.
export record Region src padded fixed : src~ghost Bytes, padded~ghost Bool, fixed~ghost Nat
    offset~Nat, offset == (if padded then 1 else 0), offset + fixed <= len src
    pad~U8, pad == (if padded then src[0] else 0)
    first~Nat, first == offset + fixed, first + pad <= len src
    data~Bytes, data == bytes.slice src first (len src - pad), len data + first + pad == len src

export transparent fn padding_fault src padded fixed -> e : src~Bytes, padded~Bool, fixed~Nat, e~Option Fault
    let first = (if padded then 1 else 0) + fixed
    if len src < first
        Some (Connection FrameSizeError)
    else if padded and first + src[0] > len src
        Some (Connection ProtocolError)
    else
        None

fn region src padded fixed -> r : src~Bytes, padded~Bool, fixed~Nat, padding_fault src padded fixed == None, r~Region src padded fixed
    let offset = if padded then 1 else 0
    let first = offset + fixed
    let pad = if padded then src[0] else 0
    Region offset pad first (bytes.slice src first (len src - pad))

export transparent fn bit flags mask -> set : flags~U8, mask~Nat, mask > 0, set~Bool
    flags / mask % 2 == 1

export transparent fn priority_size flags -> n : flags~U8, n~Nat
    if bit flags 32 then 5 else 0

# A successful decoding carries its original frame as an erased index.
# Connection-dependent rules (including applying SETTINGS in order) belong
# to the caller. Extension frames retain their bytes in the original frame.
export enum Body f : f~ghost Frame
    Data data end_stream                         : f.header.kind == 0, f.header.stream > 0, data~Region f.payload (bit f.header.flags 8) 0, end_stream~Bool, end_stream == bit f.header.flags 1
    Headers fragment info end_stream end_headers : f.header.kind == 1, f.header.stream > 0, fragment~Region f.payload (bit f.header.flags 8) (priority_size f.header.flags),
                                                   info~Option PriorityInfo, info == (if bit f.header.flags 32 then Some (priority f.payload fragment.offset) else None), end_stream~Bool, end_stream == bit f.header.flags 1, end_headers~Bool, end_headers == bit f.header.flags 4
    Priority info                                : f.header.kind == 2, f.header.stream > 0, len f.payload == 5, info~PriorityInfo, info == priority f.payload 0
    Reset code                                   : f.header.kind == 3, f.header.stream > 0, len f.payload == 4, code~U32, code == word f.payload 0
    SettingsAck                                  : f.header.kind == 4, f.header.stream == 0, bit f.header.flags 1, len f.payload == 0
    Parameters settings                          : f.header.kind == 4, f.header.stream == 0, not (bit f.header.flags 1), settings~Settings, settings.data == f.payload
    PushPromise promised fragment end_headers    : f.header.kind == 5, f.header.stream > 0, promised~StreamId, promised > 0,
                                                   fragment~Region f.payload (bit f.header.flags 8) 4, promised == stream_id f.payload fragment.offset, end_headers~Bool, end_headers == bit f.header.flags 4
    Ping opaque ack                              : f.header.kind == 6, f.header.stream == 0, opaque~Bytes, opaque == f.payload, len opaque == 8, ack~Bool, ack == bit f.header.flags 1
    GoAway last code debug_data                  : f.header.kind == 7, f.header.stream == 0, len f.payload >= 8, last~StreamId, code~U32, debug_data~Bytes,
                                                   last == stream_id f.payload 0, code == word f.payload 4, debug_data == bytes.slice f.payload 8 (len f.payload)
    WindowUpdate increment                       : f.header.kind == 8, len f.payload == 4, increment~StreamId, increment > 0, increment == stream_id f.payload 0
    Continuation fragment end_headers            : f.header.kind == 9, f.header.stream > 0, fragment~Bytes, fragment == f.payload, end_headers~Bool, end_headers == bit f.header.flags 4
    Extension                                    : f.header.kind > 9

# Structural validity and the RFC error scope, decidable from one raw frame.
# For simultaneous violations the stream-ID check takes precedence.
export transparent fn layout_fault f -> e : f~Frame, e~Option Fault
    let h = f.header
    let id = h.stream
    let k = h.kind
    let b = f.payload
    let size = len b
    let padded = bit h.flags 8
    let wrong_stream = if k == 4 or k == 6 or k == 7 then id != 0 else k <= 9 and k != 8 and id == 0
    if wrong_stream
        Some (Connection ProtocolError)
    else
        match k
            0 -> padding_fault b padded 0
            1 -> padding_fault b padded (priority_size h.flags)
            2 -> if size == 5 then None else Some (Stream id FrameSizeError)
            3 -> if size == 4 then None else Some (Connection FrameSizeError)
            4 -> if size % 6 != 0 or (bit h.flags 1 and size != 0) then Some (Connection FrameSizeError) else None
            5 ->
                match padding_fault b padded 4
                    Some e -> Some e
                    None   -> if stream_id b (if padded then 1 else 0) == 0 then Some (Connection ProtocolError) else None
            6 -> if size == 8 then None else Some (Connection FrameSizeError)
            7 -> if size >= 8 then None else Some (Connection FrameSizeError)
            8 ->
                if size != 4 then Some (Connection FrameSizeError) else if stream_id b 0 != 0 then None else if id == 0 then Some (Connection ProtocolError) else Some (Stream id ProtocolError)
            _ -> None

fn body f -> result : f~Frame, layout_fault f == None, result~Body f
    let b = f.payload
    let h = f.header
    let padded = bit h.flags 8
    let es = bit h.flags 1
    let eh = bit h.flags 4
    match h.kind
        0 -> Data (region b padded 0) es
        1 ->
            let n = priority_size h.flags
            let d = region b padded n
            let p = if n == 5 then Some (priority b d.offset) else None
            Headers d p es eh
        2 -> Priority (priority b 0)
        3 -> Reset (word b 0)
        4 -> if es then SettingsAck else Parameters (Settings b)
        5 ->
            let d = region b padded 4
            PushPromise (stream_id b d.offset) d eh
        6 -> Ping b es
        7 -> GoAway (stream_id b 0) (word b 4) (bytes.slice b 8 (len b))
        8 -> WindowUpdate (stream_id b 0)
        9 -> Continuation b eh
        _ -> Extension

export transparent fn fault_of f r -> e : f~ghost Frame, r~Result (Body f) Fault, e~Option Fault
    match r
        Ok _    -> None
        Err why -> Some why

# Every structurally valid frame decodes. Each rejection has exactly the
# error code and stream or connection scope given by layout_fault.
export fn decode f -> r : f~Frame, r~Result (Body f) Fault, fault_of f r == layout_fault f
    match layout_fault f
        Some why -> Err why
        None     -> Ok (body f)

# Every fragment octet is the corresponding octet of the original payload.
export lemma region_octet src padded fixed r k : src~Bytes, padded~Bool, fixed~Nat, r~Region src padded fixed, k~Nat, k < len r.data
    ensures r.data[k] == src[r.first + k]
    proof
        have bytes.slice_at src r.first (len src - r.pad) k
