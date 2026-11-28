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
    Stream id code : id~StreamId, id > 0, code~Code

export record PriorityInfo
    exclusive~Bool
    dependency~StreamId
    weight~Nat, 1 <= weight, weight <= 256

export record Setting
    id~U16
    value~U32

fn word b i -> n : b~Bytes, i~Nat, i + 4 <= len b, n~U32
    16777216 * b[i] + 65536 * b[i + 1] + 256 * b[i + 2] + b[i + 3]

fn stream_id b i -> n : b~Bytes, i~Nat, i + 4 <= len b, n~StreamId
    word b i % 2147483648

fn priority b i -> p : b~Bytes, i~Nat, i + 5 <= len b, p~PriorityInfo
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
export record Region src fixed : src~ghost Bytes, fixed~ghost Nat
    offset~Nat, offset <= 1
    pad~U8
    first~Nat, first == offset + fixed, first + pad <= len src
    data~Bytes, data == bytes.slice src first (len src - pad), len data + first + pad == len src

fn region src padded fixed -> r : src~Bytes, padded~Bool, fixed~Nat, r~Result (Region src fixed) Fault
    let offset = if padded then 1 else 0
    let first = offset + fixed
    if len src < first
        Err (Connection FrameSizeError)
    else
        let pad = if padded then src[0] else 0
        if first + pad > len src then Err (Connection ProtocolError) else Ok (Region offset pad first (bytes.slice src first (len src - pad)))

export transparent fn bit flags mask -> set : flags~U8, mask~Nat, mask > 0, set~Bool
    flags / mask % 2 == 1

export transparent fn priority_size flags -> n : flags~U8, n~Nat
    if bit flags 32 then 5 else 0

export enum Body f : f~ghost Frame
    Data data end_stream : f.header.kind == 0, f.header.stream > 0, data~Region f.payload 0, end_stream~Bool, end_stream == bit f.header.flags 1
    Headers fragment info end_stream end_headers : f.header.kind == 1, f.header.stream > 0, fragment~Region f.payload (priority_size f.header.flags),
        info~Option PriorityInfo, end_stream~Bool, end_stream == bit f.header.flags 1, end_headers~Bool, end_headers == bit f.header.flags 4
    Priority info : f.header.kind == 2, f.header.stream > 0, len f.payload == 5, info~PriorityInfo
    Reset code : f.header.kind == 3, f.header.stream > 0, len f.payload == 4, code~U32, code == word f.payload 0
    SettingsAck : f.header.kind == 4, f.header.stream == 0, bit f.header.flags 1, len f.payload == 0
    Parameters settings : f.header.kind == 4, f.header.stream == 0, not (bit f.header.flags 1), settings~Settings, settings.data == f.payload
    PushPromise promised fragment end_headers : f.header.kind == 5, f.header.stream > 0, promised~StreamId, promised > 0,
        fragment~Region f.payload 4, end_headers~Bool, end_headers == bit f.header.flags 4
    Ping opaque ack : f.header.kind == 6, f.header.stream == 0, opaque~Bytes, opaque == f.payload, len opaque == 8, ack~Bool, ack == bit f.header.flags 1
    GoAway last code debug_data : f.header.kind == 7, f.header.stream == 0, len f.payload >= 8, last~StreamId, code~U32, debug_data~Bytes,
        last == stream_id f.payload 0, code == word f.payload 4, debug_data == bytes.slice f.payload 8 (len f.payload)
    WindowUpdate increment : f.header.kind == 8, len f.payload == 4, increment~StreamId, increment > 0, increment == stream_id f.payload 0
    Continuation fragment end_headers : f.header.kind == 9, f.header.stream > 0, fragment~Bytes, fragment == f.payload, end_headers~Bool, end_headers == bit f.header.flags 4
    Extension : f.header.kind > 9

export fn decode f -> r : f~Frame, r~Result (Body f) Fault
    let b = f.payload
    let h = f.header
    let id = h.stream
    let padded = bit h.flags 8
    let es = bit h.flags 1
    let eh = bit h.flags 4
    match h.kind
        0 ->
            if id == 0
                Err (Connection ProtocolError)
            else
                let d = try region b padded 0
                Ok (Data d es)
        1 ->
            if id == 0
                Err (Connection ProtocolError)
            else
                let n = priority_size h.flags
                let d = try region b padded n
                let p = if n == 5 then Some (priority b d.offset) else None
                Ok (Headers d p es eh)
        2 ->
            if id == 0 then Err (Connection ProtocolError) else if len b != 5 then Err (Stream id FrameSizeError) else Ok (Priority (priority b 0))
        3 ->
            if id == 0 then Err (Connection ProtocolError) else if len b != 4 then Err (Connection FrameSizeError) else Ok (Reset (word b 0))
        4 ->
            if id != 0 then Err (Connection ProtocolError) else if len b % 6 != 0 then Err (Connection FrameSizeError) else if not es then Ok (Parameters (Settings b)) else if len b == 0 then Ok SettingsAck else Err (Connection FrameSizeError)
        5 ->
            if id == 0
                Err (Connection ProtocolError)
            else
                let d = try region b padded 4
                let promised = stream_id b d.offset
                if promised == 0 then Err (Connection ProtocolError) else Ok (PushPromise promised d eh)
        6 ->
            if id != 0 then Err (Connection ProtocolError) else if len b != 8 then Err (Connection FrameSizeError) else Ok (Ping b es)
        7 ->
            if id != 0 then Err (Connection ProtocolError) else if len b < 8 then Err (Connection FrameSizeError) else Ok (GoAway (stream_id b 0) (word b 4) (bytes.slice b 8 (len b)))
        8 ->
            if len b != 4
                Err (Connection FrameSizeError)
            else
                let increment = stream_id b 0
                if increment > 0 then Ok (WindowUpdate increment) else if id == 0 then Err (Connection ProtocolError) else Err (Stream id ProtocolError)
        9 ->
            if id == 0 then Err (Connection ProtocolError) else Ok (Continuation b eh)
        _ -> Ok Extension
