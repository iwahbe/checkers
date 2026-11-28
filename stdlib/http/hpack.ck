# RFC 7541 header compression for HTTP/2. Keep a context per direction.
module std.http.hpack

import std.http.hpack.decoder
import std.http.hpack.encoder
import std.http.hpack.table (Field)

export type Context = c~decoder.Context
export type Input = x~encoder.Input
export type Encoded = b~encoder.Encoded
export type Block = b~decoder.Block

# The initial dynamic table capacity is 4096 bytes.
export transparent fn initial -> c : c~Context
    decoder.initial

# Apply an acknowledged SETTINGS_HEADER_TABLE_SIZE in connection order.
export transparent fn settings c maximum -> next : c~Context, maximum~U32, next~Context
    decoder.settings c maximum

# Allow the encoder to index this field.
export transparent fn indexable name value -> x : name~Bytes, value~Bytes, len name <= 4294967295, len value <= 4294967295, x~Input
    encoder.indexable (Field name value)

# Preserve the never-indexed representation even for an exact table match.
export transparent fn never_index name value -> x : name~Bytes, value~Bytes, len name <= 4294967295, len value <= 4294967295, x~Input
    encoder.never_index (Field name value)

export transparent fn header_size xs -> n : xs~List Input, n~Nat
    encoder.header_size xs

export transparent fn encode c xs -> b : c~Context, xs~List Input, b~Encoded
    encoder.encode c xs

export transparent fn decode c src wire_limit header_limit -> r : c~Context, src~Bytes, wire_limit~Nat, header_limit~Nat,
                                                                  r~Result Block (decoder.Error src), decoder.valid src r c.maximum header_limit
    decoder.decode c src wire_limit header_limit

# Decoding recovers the ordered fields, never-indexed flags, and next context.
export lemma decode_after_encode c xs wire_limit limit : c~Context, xs~List Input, wire_limit~Nat, len (encode c xs).data <= wire_limit,
                                                         limit~Nat, header_size xs <= limit
    let b = encode c xs
    ensures decoder.recovered b.data (decode c b.data wire_limit limit) b.context xs
    proof
        have encoder.decode_after_encode c xs wire_limit limit
