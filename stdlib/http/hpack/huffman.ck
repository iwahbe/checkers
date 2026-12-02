# RFC 7541 §5.2 and Appendix B. The bit reader carries its position
# through the code tree; a string must end at a permitted padding node.
module std.http.hpack.huffman

import std.http.hpack.bits (Bit, bit_at)
import std.http.hpack.words
import std.http.hpack.codes
import std.array
import std.list

export enum Error
    EndOfStreamSymbol
    BadPadding
    OutputLimit

# Specification in reading order, independent of output storage and limits.
# None means EOS or illegal padding. A leaf emits exactly one byte.
fn prepend value tail -> model : value~U8, tail~Option (List U8), model~Option (List U8)
    match tail
        None    -> None
        Some xs -> Some (value :: xs)

export transparent fn symbols src pos node -> r : src~Bytes, pos~Nat, pos <= 8 * len src,
                                                  node~U8, r~Option (List U8)
    decreasing 8 * len src - pos
    if pos == 8 * len src
        if codes.padded node then Some [] else None
    else
        let (tag, value) = codes.edge node (bit_at src pos)
        if tag == 0
            symbols src (pos + 1) value
        else if tag == 1
            prepend value (symbols src (pos + 1) 0)
        else
            None

export transparent fn agrees model rev remaining result -> b : model~Option (List U8), rev~List U8,
                                                               remaining~Nat, result~Result Bytes Error, b~Bool
    match (model, result)
        (Some tail, Ok out) -> list.length tail <= remaining and array.to_list out == list.reverse rev ++ tail
        (Some tail, Err _)  -> list.length tail > remaining
        (None, Err _)       -> True
        (None, Ok _)        -> False

fn walk src pos node rev remaining -> r : src~Bytes, pos~Nat, pos <= 8 * len src,
                                          node~U8, rev~List U8, remaining~Nat, r~Result Bytes Error,
                                          agrees (symbols src pos node) rev remaining r
    decreasing 8 * len src - pos
    if pos == 8 * len src
        if codes.padded node
            have array.to_list_from_list (list.reverse rev)
            have list.append_nil (list.reverse rev)
            Ok (array.from_list (list.reverse rev))
        else
            Err BadPadding
    else
        let (tag, value) = codes.edge node (bit_at src pos)
        if tag == 0
            walk src (pos + 1) value rev remaining
        else if tag >= 2
            Err EndOfStreamSymbol
        else if remaining == 0
            Err OutputLimit
        else
            let r = walk src (pos + 1) 0 (value :: rev) (remaining - 1)
            have agrees (symbols src (pos + 1) 0) (value :: rev) (remaining - 1) r
            have emitted (symbols src (pos + 1) 0) value rev remaining r
            r

lemma emitted model value rev remaining r : model~Option (List U8), value~U8, rev~List U8,
                                            remaining~Nat, remaining > 0, r~Result Bytes Error,
                                            agrees model (value :: rev) (remaining - 1) r
    ensures agrees (prepend value model) rev remaining r
    proof
        match model
            None      -> auto
            Some tail -> have list.reverse_cons_append rev value tail

export fn decode src limit -> r : src~Bytes, limit~Nat, r~Result Bytes Error,
                                  agrees (symbols src 0 0) [] limit r
    walk src 0 0 [] limit

check decode b"\xf1\xe3\xc2\xe5\xf2\x3a\x6b\xa0\xab\x90\xf4\xff" 15 == Ok b"www.example.com"
check decode b"\xff" 100 == Err BadPadding
check decode b"\xff\xff\xff\xff" 100 == Err EndOfStreamSymbol

# Evaluate the code tree on a mathematical bit sequence.
fn scan xs node -> r : xs~List Bit, node~U8, r~Option (List U8)
    match xs
        []        -> if codes.padded node then Some [] else None
        b :: tail ->
            let (tag, value) = codes.edge node b
            if tag == 0 then scan tail value else if tag == 1 then prepend value (scan tail 0) else None

lemma scan_wire src pos node : src~Bytes, pos~Nat, pos <= 8 * len src, node~U8
    ensures symbols src pos node == scan (bits.stream src pos) node
    proof
        decreasing 8 * len src - pos
        if pos == 8 * len src
            auto
        else
            let (tag, v) = codes.edge node (bit_at src pos)
            if tag == 0 then have scan_wire src (pos + 1) v else have scan_wire src (pos + 1) 0

lemma consume code rest node symbol : code~List Bit, rest~List Bit, node~U8, symbol~U8, words.spells node code symbol
    ensures scan (code ++ rest) node == prepend symbol (scan rest 0)
    proof
        match code
            []        -> auto
            b :: tail ->
                let (tag, v) = codes.edge node b
                if tag == 0 then have consume tail rest v symbol else auto

fn accepted_padding n -> ok : n~Nat, ok~Nat
    if scan (bits.ones n) 0 == Some [] then 1 else 0

lemma padding_ok n : n~Nat, n <= 7
    ensures accepted_padding n == 1
    proof
        have accepted_padding 0 == 1
        have accepted_padding 1 == 1
        have accepted_padding 2 == 1
        have accepted_padding 3 == 1
        have accepted_padding 4 == 1
        have accepted_padding 5 == 1
        have accepted_padding 6 == 1
        have accepted_padding 7 == 1

fn codewords octets -> xs : octets~List U8, xs~List Bit
    match octets
        []        -> []
        v :: rest -> words.word v ++ codewords rest

lemma consume_all octets suffix : octets~List U8, suffix~List Bit, scan suffix 0 == Some []
    ensures scan (codewords octets ++ suffix) 0 == Some octets
    proof
        match octets
            []        -> auto
            v :: rest ->
                have consume_all rest suffix
                have list.append_assoc (words.word v) (codewords rest) suffix
                have consume (words.word v) (codewords rest ++ suffix) 0 v

fn write src i w -> next : src~Bytes, i~Nat, i <= len src, w~bits.Writer, next~bits.Writer,
                           bits.buffered next == bits.buffered w ++ codewords (list.drop i (array.to_list src))
    decreasing len src - i
    if i == len src
        have list.append_nil (bits.buffered w)
        w
    else
        let byte = src[i]
        let code = words.word byte
        let next = bits.feed w code
        have array_element src i
        have list.append_assoc (bits.buffered w) code (codewords (list.drop (i + 1) (array.to_list src)))
        write src (i + 1) next

lemma array_element src i : src~Bytes, i~Nat, i < len src
    ensures list.drop i (array.to_list src) == src[i] :: list.drop (i + 1) (array.to_list src)
    proof
        have array.from_list_to_list src
        have at_drop (array.to_list src) i

lemma at_drop octets i : octets~List U8, i~Nat, i < list.length octets
    ensures list.drop i octets == (array.from_list octets)[i] :: list.drop (i + 1) octets
    proof
        match octets
            []        -> auto
            v :: rest ->
                have array.from_list_cons v rest i
                if i > 0 then have at_drop rest (i - 1) else auto

export fn encode src -> wire : src~Bytes, wire~Bytes, symbols wire 0 0 == Some (array.to_list src)
    let w = write src 0 (bits.Writer [] [])
    let wire = bits.close w
    have padding_ok (bits.padding w.carry)
    have consume_all (array.to_list src) (bits.ones (bits.padding w.carry))
    have scan_wire wire 0 0
    wire

export lemma decode_after_encode src limit : src~Bytes, limit~Nat, len src <= limit
    ensures decode (encode src) limit == Ok src
    proof
        have array.from_list_to_list src
        match decode (encode src) limit
            Ok out -> have array.from_list_to_list out
            Err _  -> auto
