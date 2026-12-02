# HPACK for Checkers

Encode and decode complete HTTP/2 header blocks according to [RFC 7541](https://www.rfc-editor.org/rfc/rfc7541). The package provides pure, stateful codecs and a byte-preserving replay CLI. It supports static and dynamic indices, all three literal forms, Huffman and raw strings, and dynamic table size updates.

## Using the decoder

Import `std.http.hpack` for the block codec, or `std.http.hpack.decoder` for the decoder-specific types. Start with `decoder.initial`, and keep a context for each direction of the connection. Pass acknowledged table-size settings to `decoder.settings` in order. Reassemble HEADERS/CONTINUATION payloads in the HTTP/2 layer before calling the decoder.

```checkers
import std.http.hpack.decoder

fn first_method -> ok : ok~Bool
    match decoder.decode decoder.initial b"\x82" 1024 4096
        Ok block -> match block.headers
            [h] -> h.field.name == b":method" and h.field.value == b"GET"
            _   -> False
        Err _ -> False
```

The last two arguments bound the compressed block length and the decoded header-list size in octets. Header-list size includes 32 bytes per field. On success, take the headers in wire order and pass `block.context` to the next decode. Fields contain arbitrary bytes and retain their indexing representation, including “never indexed.” The HTTP layer is responsible for field-name and pseudo-header validation.

On failure, the result carries the byte offset and reason. A Huffman error points to the enclosing string's length prefix. The decoder returns a complete block or an error atomically. Treat compression errors as connection failures. A caller that abandons decoding after hitting a local limit must also abandon that compression context, since the peer may already have changed its table.

Prefixed integers support values through 2³²−1 and at most five continuation octets. RFC 7541 §5.1 permits implementation limits. Set the local table and header-list limits to match your application's memory budget. Dynamic lookups and eviction when full take linear time in the number of resident entries.

## Using the encoder

Create an `encoder.Input` per field. Use `encoder.never_index` for sensitive values, including when forwarding a field that arrived with the never-indexed flag. Use `encoder.indexable` to allow compression using the static and dynamic tables. Names and values are raw bytes, each at most 2³²−1 bytes. The constructors enforce this bound.

```checkers
import std.http.hpack (Context, Encoded)

fn request c -> block : c~Context, block~Encoded
    let method = hpack.indexable b":method" b"GET"
    let credential = hpack.never_index b"authorization" b"Bearer example"
    hpack.encode c [method, credential]
```

Send `block.data` and use `block.context` for the next outbound block. Start with `decoder.initial` and apply the peer’s acknowledged size settings with `decoder.settings`. Keep the outbound context separate from the inbound context. An empty input list can still produce bytes when a table-size update is pending.

Indexable fields use an exact table reference when available. Literals reuse a matching name and use Huffman coding when it reduces the string length. New indexable fields that fit are inserted. Larger fields are sent without indexing so they do not evict the table.

`encoder.decode_after_encode c inputs wire_limit header_limit` proves that a decoder starting at `c` accepts the emitted block when the wire limit covers its byte length and the header limit covers `encoder.header_size inputs`. Its postcondition, `decoder.recovered`, gives the exact next context, equal names and values in input order, and the never-indexed flag exactly where requested. The result applies across blocks by passing the returned context into the next call. HPACK permits multiple encodings of the same fields.

## Replay CLI

From this directory:

```sh
ckc build --release main.ck -o /tmp/hpack-replay
printf '82\n' | /tmp/hpack-replay
```

Each hex input line is one block, including an empty line for an empty block. The output for the example is `3a6d6574686f64 474554` (the bytes of `:method` and `GET`) and a line containing a single period. Each field gets one line in order, so duplicate names and empty values survive. A line of the form `+00000400` applies an acknowledged 32-bit table ceiling in hex. The command `reset` starts a fresh story. A malformed command or failed block stops replay with a nonzero status. The CLI bounds both compressed and decoded blocks at 1 MiB.

## Proofs and conformance

- `integer.ck` proves that a successful parse consumes a nonempty prefix inside the input and returns the prefix value or the sentinel plus the value of precisely the terminated little-endian base-128 suffix. `integer.read_after_write` recovers the original 32-bit value at any offset and stops at the end of the encoding.
- `table.ck` ties the cached byte count to the sum of field costs in the record type. Insertion and resizing prove that eviction retains exactly the longest newest-first prefix that fits. Lookup agrees with the element at the requested index.
- `huffman.ck` proves agreement with a bit-by-bit decoding specification over the Appendix B tree. A successful output contains the specified octets in order and fits the supplied limit. A well-formed string that fits the limit must succeed. The tree and accepted padding states are generated from the published 257 codewords. `huffman.decode_after_encode` proves that any byte string survives encoding and decoding when the output limit covers its length. The encoder packs each codeword as it reads the input and retains at most seven unfinished bits between octets.
- `decoder.ck` proves cursor progress, bounded error positions, termination of the pure block parser, and bounds on successful header lists and table capacity. Closed checks cover state transitions and malformed frames. The RFC is expressed in prose; interoperability testing independently exercises the mapping from wire representations to these contracts.

To inspect the proofs and run the conformance checks:

```sh
ckc check --deny-warnings verification.ck main.ck
python3 check_codebook.py /tmp/hpack-replay
git clone https://github.com/http2jp/hpack-test-case.git /tmp/hpack-stories
git -C /tmp/hpack-stories checkout 8a1406e7d14bfcb6c046021f13cc15cfb162726d
python3 corpus.py /tmp/hpack-replay /tmp/hpack-stories
```

The codebook check feeds each symbol at all eight bit alignments through the executable, including rejection of EOS. The upstream interoperability runner compares every decoded field and its position across blocks and starts fresh for each story. Python is needed only for these development tools. `generate_codes.py` regenerates `codes.ck` and `words.ck` from the Appendix B data. The static table was transcribed via [python-hyper/hpack](https://github.com/python-hyper/hpack/tree/6aa8c0b2265f558f7184047aa09dcc573e625f82) under the included MIT license.
