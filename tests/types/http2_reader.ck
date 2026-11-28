module http2_reader

import std.http.h2.frame (Frame, Header, Clean, ShortHeader, ShortPayload, SizeError)
import std.http.h2.reader (Reader, Paused, Yield)
import std.array
import std.bytes

let START = reader.initial 16384
# Include an unknown kind, all flags, and a set reserved bit on the wire.
let RAW = b"\x00\x00\x03\xfa\xff\x80\x00\x00\x07abc"
let F = Frame (Header 3 250 255 7) b"abc"
let EMPTY = Frame (Header 0 6 0 0) b""
let BIG = b"\x00\x40\x01\x00\x00\x00\x00\x00\x03"

# Split the header and the body over several feeds, including empty feeds.
let A = reader.feed START b"\x00\x00"
check A.frames == [] and reader.eof A.reader == ShortHeader 0 7
let B = reader.feed A.reader b"\x03\xfa\xff\x80\x00\x00\x07"
check B.frames == [] and reader.eof B.reader == ShortPayload 0 F.header 3
let C = reader.feed B.reader b"a"
check (reader.feed C.reader b"").reader == C.reader
let D = reader.feed C.reader (b"bc" ++ frame.encode EMPTY ++ RAW ++ BIG ++ b"ignored")
check D.frames == [F, EMPTY, F] and reader.eof D.reader == SizeError 33 (Header 16385 0 0 3)
check (reader.feed D.reader RAW).reader == D.reader and (reader.feed D.reader RAW).frames == []
check reader.eof (reader.feed START (RAW ++ frame.encode EMPTY)).reader == Clean

# A caller may split at any octet, including both ends of a chunk.
export lemma split s first second : s~Reader, first~Bytes, second~Bytes
    let a = reader.feed s first
    let b = reader.feed a.reader second
    let c = reader.feed s (first ++ second)
    ensures a.frames ++ b.frames == c.frames and reader.eof b.reader == reader.eof c.reader
    proof
        have reader.chunk_independence s first second b""
        have reader.at_eof b.reader
        have reader.at_eof c.reader

fn splits src i -> ok : src~Bytes, i~Nat, i <= len src, ok~Bool
    decreasing len src - i
    let a = reader.feed START (bytes.slice src 0 i)
    let b = reader.feed a.reader (bytes.slice src i (len src))
    let expected = frame.read_all src 16384
    a.frames ++ b.frames == expected.frames and reader.eof b.reader == expected.end and (i == len src or splits src (i + 1))

check splits (RAW ++ frame.encode EMPTY ++ RAW) 0
check splits (RAW ++ BIG ++ RAW) 0
check splits (RAW ++ b"\x00\x00") 0
check splits (RAW ++ b"\x00\x00\x03\xfa\xff\x80\x00\x00\x07a") 0

# Process one frame, apply a newly negotiated receive limit, then resume at
# the returned cursor in the same chunk. The absolute offset stays at nine.
fn changed_limit -> ok : ok~Bool
    let ack = Frame (Header 0 4 1 0) b""
    let data = frame.encode ack ++ BIG
    match reader.next START data 0
        Paused _          -> False
        Yield f pos state ->
            let raised = reader.with_limit state 32768
            match reader.next raised data pos
                Yield _ _ _    -> False
                Paused waiting -> f == ack and pos == 9 and reader.eof waiting == ShortPayload 9 (Header 16385 0 0 3) 16385

check changed_limit

# Cross the fragment-coalescing threshold twice before completing this frame.
fn many_fragments -> ok : ok~Bool
    let slab = array.repeat 4095 97
    let a = reader.feed START (b"\x00\x20\x02\xfe\x00\x00\x00\x00\x01" ++ slab)
    let b = reader.feed a.reader b"x"
    let c = reader.feed b.reader (slab ++ b"y")
    let d = reader.feed c.reader b"z!"
    match d.frames
        [f] -> a.frames == [] and b.frames == [] and c.frames == [] and f.payload == slab ++ b"x" ++ slab ++ b"yz!" and reader.eof d.reader == Clean
        _   -> False

check many_fragments
