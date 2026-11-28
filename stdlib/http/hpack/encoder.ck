# HPACK block encoding, RFC 7541 §§4–6. One context per direction.
module std.http.hpack.encoder

import std.http.hpack.decoder (Context)
import std.http.hpack.table (Field)
import std.http.hpack.wire

export type Input = x~wire.Input

export transparent fn header_size inputs -> n : inputs~List Input, n~Nat
    wire.list_size inputs

# Each literal's length must fit the package's 32-bit HPACK integer limit.
export fn indexable f -> x : f~Field, len f.name <= 4294967295, len f.value <= 4294967295,
                             x~Input, x.field == f, not x.sensitive
    wire.Input f False

# The decoder preserves the never-indexed flag, including on an exact table hit.
export fn never_index f -> x : f~Field, len f.name <= 4294967295, len f.value <= 4294967295,
                               x~Input, x.field == f, x.sensitive
    wire.Input f True

export record Encoded
    data~Bytes
    context~Context

export fn encode c inputs -> block : c~Context, inputs~List Input, block~Encoded,
                                     block.data == (wire.write c.dynamic c.maximum c.required inputs).data,
                                     block.context == Context (wire.write c.dynamic c.maximum c.required inputs).dynamic c.maximum c.maximum
    let out = wire.write c.dynamic c.maximum c.required inputs
    Encoded out.data (Context out.dynamic c.maximum c.maximum)

# Successful decoding recovers all raw fields in order, the confidentiality
# choice for each field, and the exact table for the following block.
export lemma decode_after_encode c inputs wire_limit header_limit : c~Context, inputs~List Input,
                                                                    wire_limit~Nat, len (encode c inputs).data <= wire_limit,
                                                                    header_limit~Nat, header_size inputs <= header_limit
    let block = encode c inputs
    ensures decoder.recovered block.data (decoder.decode c block.data wire_limit header_limit) block.context inputs
    proof
        have decoder.decode_written c inputs wire_limit header_limit
