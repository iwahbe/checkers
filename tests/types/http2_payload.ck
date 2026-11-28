module http2_payload

import std.http.h2.frame (Header, Frame, StreamId)
import std.http.h2.payload (Data, Headers, Priority, PriorityInfo, Reset, SettingsAck, Parameters, Setting, PushPromise, Ping, GoAway, WindowUpdate, Continuation, Extension, Connection, Stream, ProtocolError, FrameSizeError)

fn raw kind flags stream data -> f : kind~U8, flags~U8, stream~StreamId, data~Bytes, len data < 16777216, f~Frame
    Frame (Header (len data) kind flags stream) data

fn fault f -> why : f~Frame, why~Option payload.Fault
    match payload.decode f
        Ok _  -> None
        Err e -> Some e

fn padded_data -> ok : ok~Bool
    match payload.decode (raw 0 0xf9 1 b"\x02abXY")
        Ok (Data r end) -> end and r.offset == 1 and r.first == 1 and r.pad == 2 and r.data == b"ab"
        _               -> False

fn headers -> ok : ok~Bool
    match payload.decode (raw 1 0x2d 3 b"\x01\x80\x00\x00\x01\xffabc\x00")
        Ok (Headers r p end complete) -> end and complete and p == Some (PriorityInfo True 1 256) and r.first == 6 and r.data == b"abc"
        _                             -> False

fn bare_headers -> ok : ok~Bool
    match payload.decode (raw 1 0 3 b"")
        Ok (Headers r p end complete) -> not end and not complete and p == None and r.data == b""
        _                             -> False

fn settings -> ok : ok~Bool
    match payload.decode (raw 4 0 0 b"\x00\x01\x00\x00\x01\x00\xff\xfe\xff\xff\xff\xff\x00\x01\x00\x00\x00\x07")
        Ok (Parameters s) ->
            len s.data == 18 and payload.setting_at s 0 == Setting 1 256 and payload.setting_at s 1 == Setting 65534 4294967295 and payload.setting_at s 2 == Setting 1 7
        _                 -> False

fn push -> ok : ok~Bool
    match payload.decode (raw 5 12 1 b"\x02\x80\x00\x00\x02h\x00\x00")
        Ok (PushPromise stream r complete) -> stream == 2 and complete and r.data == b"h"
        _                                  -> False

fn go_away -> ok : ok~Bool
    match payload.decode (raw 7 255 0 b"\xff\xff\xff\xff\x01\x02\x03\x04dbg")
        Ok (GoAway last code debug) -> last == 2147483647 and code == 16909060 and debug == b"dbg"
        _                           -> False

check padded_data and headers and bare_headers and settings and push
check payload.decode (raw 2 255 1 b"\x00\x00\x00\x00\x00") == Ok (Priority (PriorityInfo False 0 1))
check payload.decode (raw 3 255 1 b"\xff\xfe\xfd\xfc") == Ok (Reset 4294901244)
check payload.decode (raw 4 255 0 b"") == Ok SettingsAck
check payload.decode (raw 6 255 0 b"12345678") == Ok (Ping b"12345678" True)
check go_away
check payload.decode (raw 8 255 0 b"\xff\xff\xff\xff") == Ok (WindowUpdate 2147483647)
check payload.decode (raw 9 4 1 b"xyz") == Ok (Continuation b"xyz" True)
check payload.decode (raw 255 255 0 b"opaque") == Ok Extension

check fault (raw 0 8 1 b"") == Some (Connection FrameSizeError)
check fault (raw 0 8 1 b"\x01") == Some (Connection ProtocolError)
check fault (raw 0 8 1 b"\x01\x00") == None
check fault (raw 0 8 1 b"\x00") == None
check fault (raw 0 0 0 b"") == Some (Connection ProtocolError)
check fault (raw 1 32 1 b"1234") == Some (Connection FrameSizeError)
check fault (raw 1 0 0 b"") == Some (Connection ProtocolError)
check fault (raw 2 0 3 b"1234") == Some (Stream 3 FrameSizeError)
check fault (raw 2 0 0 b"12345") == Some (Connection ProtocolError)
check fault (raw 3 0 3 b"12345") == Some (Connection FrameSizeError)
check fault (raw 4 0 0 b"12345") == Some (Connection FrameSizeError)
check fault (raw 4 1 0 b"123456") == Some (Connection FrameSizeError)
check fault (raw 4 0 1 b"") == Some (Connection ProtocolError)
check fault (raw 5 0 1 b"\x80\x00\x00\x00") == Some (Connection ProtocolError)
check fault (raw 5 8 1 b"\x02\x00\x00\x00\x02x") == Some (Connection ProtocolError)
check fault (raw 6 0 0 b"1234567") == Some (Connection FrameSizeError)
check fault (raw 6 0 1 b"12345678") == Some (Connection ProtocolError)
check fault (raw 7 0 0 b"1234567") == Some (Connection FrameSizeError)
check fault (raw 8 0 0 b"\x80\x00\x00\x00") == Some (Connection ProtocolError)
check fault (raw 8 0 3 b"\x80\x00\x00\x00") == Some (Stream 3 ProtocolError)
check fault (raw 8 0 3 b"123") == Some (Connection FrameSizeError)
check fault (raw 9 4 0 b"") == Some (Connection ProtocolError)

# A caller can establish acceptance of every extension frame, even with
# unknown flags or a future stream-ID convention.
export lemma accept_extension f : f~Frame, f.header.kind > 9
    ensures payload.fault_of f (payload.decode f) == None
