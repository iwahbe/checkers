# Boundary conditions and examples for the public decoder interface.
module verification

import std.http.hpack

import std.http.hpack.decoder (Context, Header, Reason, Never, Incremental, Indexed)
import std.http.hpack.table (Field)
import std.http.hpack.huffman
import std.http.hpack.integer
import std.http.hpack.encoder

fn failure c wire limit -> why : c~Context, wire~Bytes, limit~Nat, why~Option Reason
    match decoder.decode c wire 1000 limit
        Err e -> Some e.reason
        Ok _  -> None

fn fields c wire -> hs : c~Context, wire~Bytes, hs~Option (List Header)
    match decoder.decode c wire 1000 1000
        Err _ -> None
        Ok b  -> Some b.headers

# The HPACK layer treats names and values as octets; preserves Never.
check fields decoder.initial b"\x10\x01\xff\x01\x00" == Some [Header (Field b"\xff" b"\x00") Never]
check failure decoder.initial b"\x80" 100 == Some decoder.BadIndex
check failure decoder.initial b"\xbe" 100 == Some decoder.BadIndex
check failure decoder.initial b"\xff" 100 == Some (decoder.Integer integer.Truncated)
check failure decoder.initial b"\xff\xff\xff\xff\xff\xff" 100 == Some (decoder.Integer integer.IntegerLimit)
check failure decoder.initial b"\x01\x02x" 100 == Some decoder.MissingBytes
check failure decoder.initial b"\x01\x81\xff" 100 == Some (decoder.Huffman huffman.BadPadding)
check failure decoder.initial b"\x82\x20" 100 == Some decoder.UnexpectedUpdate
check failure decoder.initial b"\x82" 42 == None
check failure decoder.initial b"\x82" 41 == Some decoder.HeaderListLimit

# After a reduction and increase, the smallest acknowledged limit must
# be signalled first, even when the next block contains no fields.
let CHANGED = decoder.settings (decoder.settings decoder.initial 0) 4096
check failure CHANGED b"" 100 == Some decoder.MissingUpdate
check failure CHANGED b"\x3f\xe1\x1f" 100 == Some decoder.MissingUpdate
check failure CHANGED b"\x20\x3f\xe1\x1f\x82" 100 == None
check failure (decoder.settings decoder.initial 0) b"\x21" 100 == Some decoder.SizeLimit

# At 34 bytes the table fits one single-byte name/value pair. The
# second insertion evicts the first, and index 62 names the newer pair.
let ONE = b"\x3f\x03\x40\x01a\x01b\x40\x01c\x01d"
check fields decoder.initial (ONE ++ b"\xbe") == Some [Header (Field b"a" b"b") Incremental, Header (Field b"c" b"d") Incremental, Header (Field b"c" b"d") Indexed]
check failure decoder.initial (ONE ++ b"\xbf") 1000 == Some decoder.BadIndex
check failure decoder.initial b"\x20\x21\x22" 0 == Some decoder.UnexpectedUpdate
check failure decoder.initial b"\x21\x20" 0 == Some decoder.UpdateOrder
check failure decoder.initial b"\x00\x00\x00" 32 == None
check failure decoder.initial b"\x01\x81\x18" 100 == Some (decoder.Huffman huffman.BadPadding)
check failure decoder.initial b"\x01\x81\x1f" 42 == Some decoder.HeaderListLimit
check fields decoder.initial b"\x01\x81\x1f" == Some [Header (Field b":authority" b"a") decoder.Without]
check integer.read b"\xff\x80\xff\xff\xff\x0f!" 0 127 == Ok (integer.Read 4294967295 6)

# Oversized incremental entries clear the table while remaining visible
# in the decoded list. The prior entry can no longer be referenced.
check failure decoder.initial (ONE ++ b"\x40\x02aa\x01b\xbe") 1000 == Some decoder.BadIndex
check failure decoder.initial b"\x01\x84\xff\xff\xff\xff" 100 == Some (decoder.Huffman huffman.EndOfStreamSymbol)

fn compressed_limit -> ok : ok~Bool
    match decoder.decode decoder.initial b"\x82" 0 100
        Err e -> e.reason == decoder.BlockLimit and e.at == 0
        Ok _  -> False
check compressed_limit

# RFC 7541 C.4.1, followed by a reference into the newly populated table.
let GET = encoder.indexable (Field b":method" b"GET")
let HOST = encoder.indexable (Field b":authority" b"www.example.com")
let REQUEST = [GET, encoder.indexable (Field b":scheme" b"http"), encoder.indexable (Field b":path" b"/"), HOST]
let FIRST = encoder.encode decoder.initial REQUEST
check FIRST.data == b"\x82\x86\x84\x41\x8c\xf1\xe3\xc2\xe5\xf2\x3a\x6b\xa0\xab\x90\xf4\xff"
check (encoder.encode FIRST.context [HOST, HOST]).data == b"\xbe\xbe"

# RFC C.4.2–3 share the first request's connection and refer to its
# :authority by different indices before and after inserting cache-control.
let CACHE = encoder.indexable (Field b"cache-control" b"no-cache")
let SECOND = encoder.encode FIRST.context (REQUEST ++ [CACHE])
check SECOND.data == b"\x82\x86\x84\xbe\x58\x86\xa8\xeb\x10\x64\x9c\xbf"
let THIRD = encoder.encode SECOND.context [GET, encoder.indexable (Field b":scheme" b"https"), encoder.indexable (Field b":path" b"/index.html"), HOST, encoder.indexable (Field b"custom-key" b"custom-value")]
check THIRD.data == b"\x82\x87\x85\xbf\x40\x88\x25\xa8\x49\xe9\x5b\xa9\x7d\x7f\x89\x25\xa8\x49\xe9\x5b\xb8\xe8\xb4\xbf"

# Never index an exact static or dynamic match. Empty strings stay raw.
let SECRET = encoder.never_index (Field b":authority" b"www.example.com")
let HIDDEN = encoder.encode FIRST.context [SECRET]
check HIDDEN.data == b"\x11\x8c\xf1\xe3\xc2\xe5\xf2\x3a\x6b\xa0\xab\x90\xf4\xff" and HIDDEN.context == FIRST.context
check (encoder.encode decoder.initial [encoder.never_index (Field b"" b"")]).data == b"\x10\x00\x00"
check (encoder.encode CHANGED []).data == b"\x20\x3f\xe1\x1f"
check (encoder.encode (decoder.settings FIRST.context 0) [HOST]).data == b"\x20\x01\x8c\xf1\xe3\xc2\xe5\xf2\x3a\x6b\xa0\xab\x90\xf4\xff"
check (encoder.encode decoder.initial [encoder.indexable (Field b"\xff" b"\x00")]).data == b"\x40\x01\xff\x01\x00"
check huffman.encode b"" == b"" and huffman.encode b"www.example.com" == b"\xf1\xe3\xc2\xe5\xf2\x3a\x6b\xa0\xab\x90\xf4\xff"

# A client can instantiate the public law for arbitrary inputs at exact limits.
export lemma at_limits c inputs : c~Context, inputs~List encoder.Input
    let b = encoder.encode c inputs
    ensures decoder.recovered b.data (decoder.decode c b.data (len b.data) (encoder.header_size inputs)) b.context inputs
    proof
        have encoder.decode_after_encode c inputs (len b.data) (encoder.header_size inputs)

check (hpack.encode hpack.initial [hpack.indexable b":method" b"GET"]).data == b"\x82"
