module http2_frame

import std.http.h2.frame (Header, Frame, NeedHeader, NeedPayload, Complete, TooLarge)

let ZERO = Frame (Header 0 254 255 2147483647) b""
check frame.read b"" 0 16384 == NeedHeader 9
check frame.read b"\x00\x00\x01\xfe\x00\x80\x00\x00" 0 16384 == NeedHeader 1
check frame.read b"\x00\x00\x01\xfe\x00\x80\x00\x00\x00" 0 16384 == NeedPayload (Header 1 254 0 0) 1
check frame.read b"\x00\x40\x01\x00\x00\x00\x00\x00\x00" 0 16384 == TooLarge (Header 16385 0 0 0)
check frame.read b"\x00\x40\x00\x00\x00\x00\x00\x00\x00" 0 16384 == NeedPayload (Header 16384 0 0 0) 16384
check frame.read b"x\x00\x00\x00\xfe\xff\xff\xff\xff\xfftail" 1 16384 == Complete ZERO 10
check frame.encode ZERO == b"\x00\x00\x00\xfe\xff\x7f\xff\xff\xff"

let PAIR = frame.encode ZERO ++ frame.encode ZERO
check frame.read_all b"" 16384 == frame.Sequence [] frame.Clean
check frame.read_all PAIR 16384 == frame.Sequence [ZERO, ZERO] frame.Clean
check frame.read_all (PAIR ++ b"x") 16384 == frame.Sequence [ZERO, ZERO] (frame.ShortHeader 18 8)
check frame.read_all (PAIR ++ b"\x00\x00\x03\x01\x00\x00\x00\x00\x01a") 16384 == frame.Sequence [ZERO, ZERO] (frame.ShortPayload 18 (Header 3 1 0 1) 2)
check frame.read_all (PAIR ++ b"\x00\x40\x01\x00\x00\x00\x00\x00\x00") 16384 == frame.Sequence [ZERO, ZERO] (frame.SizeError 18 (Header 16385 0 0 0))

# A caller can advance past one encoded frame, then read the following frame.
export lemma adjacent pre a b limit : pre~Bytes, a~Frame, b~Frame, limit~frame.ReceiveLimit,
                                      a.header.length <= limit, b.header.length <= limit
    let first = frame.encode a
    let wire = pre ++ first ++ frame.encode b
    ensures frame.read wire (len pre) limit == Complete a (len pre + len first) and frame.read wire (len pre + len first) limit == Complete b (len wire)
    proof
        have frame.read_after_write pre a (frame.encode b) limit
        have frame.read_after_write (pre ++ first) b b"" limit
