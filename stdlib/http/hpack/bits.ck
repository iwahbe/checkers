# MSB-first bits for HPACK Huffman codes. A partial final octet is
# completed with one bits, the prefix of EOS required by RFC 7541.
module std.http.hpack.bits

import std.list
import std.array

export type Bit = v~Nat, v < 2

# One octet expanded from its most significant bit.
export fn octet b -> xs : b~U8, xs~List Bit
    [b / 128, b / 64 % 2, b / 32 % 2, b / 16 % 2, b / 8 % 2, b / 4 % 2, b / 2 % 2, b % 2]

fn join a b c d e f g h -> v : a~Bit, b~Bit, c~Bit, d~Bit, e~Bit, f~Bit, g~Bit, h~Bit, v~U8,
                               octet v == [a, b, c, d, e, f, g, h]
    let v = 128 * a + 64 * b + 32 * c + 16 * d + 8 * e + 4 * f + 2 * g + h
    have v / 128 % 2 == a
    have v / 64 % 2 == b
    have v / 32 % 2 == c
    have v / 16 % 2 == d
    have v / 8 % 2 == e
    have v / 4 % 2 == f
    have v / 2 % 2 == g
    have v / 1 % 2 == h
    v

export transparent fn unpack octets -> xs : octets~List U8, xs~List Bit
    match octets
        []        -> []
        v :: rest -> octet v ++ unpack rest

export transparent fn ones n -> xs : n~Nat, xs~List Bit
    if n == 0 then [] else 1 :: ones (n - 1)

# Pack octets from the front so only the final group can need padding.
export transparent fn padding xs -> n : xs~List Bit, n~Nat, n <= 7
    (8 - list.length xs % 8) % 8

fn pack_list xs -> v : xs~List Bit, v~List U8, unpack v == xs ++ ones (padding xs)
    match xs
        []                                           -> []
        [a]                                          -> [join a 1 1 1 1 1 1 1]
        [a, b]                                       -> [join a b 1 1 1 1 1 1]
        [a, b, c]                                    -> [join a b c 1 1 1 1 1]
        [a, b, c, d]                                 -> [join a b c d 1 1 1 1]
        [a, b, c, d, e]                              -> [join a b c d e 1 1 1]
        [a, b, c, d, e, f]                           -> [join a b c d e f 1 1]
        [a, b, c, d, e, f, g]                        -> [join a b c d e f g 1]
        a :: b :: c :: d :: e :: f :: g :: h :: tail -> join a b c d e f g h :: pack_list tail

let MASKS = b"\x80\x40\x20\x10\x08\x04\x02\x01"
export fn bit_at src pos -> b : src~Bytes, pos~Nat, pos < 8 * len src, b~Bit
    let mask = MASKS[pos % 8]
    have mask > 0
    (src[pos / 8] / mask) % 2

export transparent fn stream src pos -> xs : src~Bytes, pos~Nat, pos <= 8 * len src, xs~List Bit
    decreasing 8 * len src - pos
    if pos == 8 * len src then [] else bit_at src pos :: stream src (pos + 1)

lemma octet_at src i : src~Bytes, i~Nat, i < len src
    ensures stream src (8 * i) == octet src[i] ++ stream src (8 * (i + 1))
    proof
        have (8 * i + 7) / 8 == i
        have (8 * i + 7) % 8 == 7
        have MASKS[7] == 1
        have bit_at src (8 * i + 7) == src[i] / 1 % 2
        have stream src (8 * i + 7) == bit_at src (8 * i + 7) :: stream src (8 * i + 8)
        have (8 * i + 6) / 8 == i
        have (8 * i + 6) % 8 == 6
        have MASKS[6] == 2
        have bit_at src (8 * i + 6) == src[i] / 2 % 2
        have stream src (8 * i + 6) == bit_at src (8 * i + 6) :: stream src (8 * i + 7)
        have (8 * i + 5) / 8 == i
        have (8 * i + 5) % 8 == 5
        have MASKS[5] == 4
        have bit_at src (8 * i + 5) == src[i] / 4 % 2
        have stream src (8 * i + 5) == bit_at src (8 * i + 5) :: stream src (8 * i + 6)
        have (8 * i + 4) / 8 == i
        have (8 * i + 4) % 8 == 4
        have MASKS[4] == 8
        have bit_at src (8 * i + 4) == src[i] / 8 % 2
        have stream src (8 * i + 4) == bit_at src (8 * i + 4) :: stream src (8 * i + 5)
        have (8 * i + 3) / 8 == i
        have (8 * i + 3) % 8 == 3
        have MASKS[3] == 16
        have bit_at src (8 * i + 3) == src[i] / 16 % 2
        have stream src (8 * i + 3) == bit_at src (8 * i + 3) :: stream src (8 * i + 4)
        have (8 * i + 2) / 8 == i
        have (8 * i + 2) % 8 == 2
        have MASKS[2] == 32
        have bit_at src (8 * i + 2) == src[i] / 32 % 2
        have stream src (8 * i + 2) == bit_at src (8 * i + 2) :: stream src (8 * i + 3)
        have (8 * i + 1) / 8 == i
        have (8 * i + 1) % 8 == 1
        have MASKS[1] == 64
        have bit_at src (8 * i + 1) == src[i] / 64 % 2
        have stream src (8 * i + 1) == bit_at src (8 * i + 1) :: stream src (8 * i + 2)
        have (8 * i + 0) / 8 == i
        have (8 * i + 0) % 8 == 0
        have MASKS[0] == 128
        have bit_at src (8 * i + 0) == src[i] / 128 % 2
        have stream src (8 * i + 0) == bit_at src (8 * i + 0) :: stream src (8 * i + 1)
        let b = src[i]
        have b / 128 % 2 == b / 128
        have octet b == [b / 128, b / 64 % 2, b / 32 % 2, b / 16 % 2, b / 8 % 2, b / 4 % 2, b / 2 % 2, b % 2]
        have append_eight (b / 128) (b / 64 % 2) (b / 32 % 2) (b / 16 % 2) (b / 8 % 2) (b / 4 % 2) (b / 2 % 2) (b % 2) (stream src (8 * i + 8))

lemma append_eight a b c d e f g h xs : a~Bit, b~Bit, c~Bit, d~Bit, e~Bit, f~Bit, g~Bit, h~Bit, xs~List Bit
    ensures [a, b, c, d, e, f, g, h] ++ xs == a :: b :: c :: d :: e :: f :: g :: h :: xs

# Octet division is unsigned and the high quotient is already one bit.
lemma at_tail src i x xs : src~Bytes, i~Nat, x~U8, xs~List U8, i + 1 + list.length xs == len src,
                           same: forall k : k~Nat, k <= list.length xs, src[i + k] == (array.from_list (x :: xs))[k]
    ensures forall k : k~Nat, k < list.length xs, src[i + 1 + k] == (array.from_list xs)[k]
    proof
        have same (1 + k)
        have array.from_list_cons x xs (1 + k)

lemma stream_list src i xs : src~Bytes, i~Nat, xs~List U8, i + list.length xs == len src,
                             same: forall k : k~Nat, k < list.length xs, src[i + k] == (array.from_list xs)[k]
    ensures stream src (8 * i) == unpack xs
    proof
        match xs
            []        -> auto
            x :: rest ->
                have same 0
                have array.from_list_cons x rest 0
                have at_tail src i x rest
                have stream_list src (i + 1) rest
                have octet_at src i

# Completed octets accumulate in reverse. Only a partial octet and one
# codeword need to be expanded into bits at any point in the encoder.
export record Writer
    rev~List U8
    carry~List Bit, list.length carry < 8

fn prefix rev tail -> xs : rev~List U8, tail~List Bit, xs~List Bit
    match rev
        []        -> tail
        b :: rest -> prefix rest (octet b ++ tail)

export transparent fn buffered w -> xs : w~Writer, xs~List Bit
    prefix w.rev w.carry

lemma extend rev xs ys : rev~List U8, xs~List Bit, ys~List Bit
    ensures prefix rev (xs ++ ys) == prefix rev xs ++ ys
    proof
        match rev
            []        -> auto
            b :: rest ->
                have list.append_assoc (octet b) xs ys
                have extend rest (octet b ++ xs) ys

fn drain rev xs -> w : rev~List U8, xs~List Bit, w~Writer, buffered w == prefix rev xs
    match xs
        a :: b :: c :: d :: e :: f :: g :: h :: tail ->
            let v = join a b c d e f g h
            have append_eight a b c d e f g h tail
            drain (v :: rev) tail
        _                                            -> Writer rev xs

export fn feed w code -> next : w~Writer, code~List Bit, next~Writer, buffered next == buffered w ++ code
    have extend w.rev w.carry code
    drain w.rev (w.carry ++ code)

fn finish rev tail -> octets : rev~List U8, tail~List U8, octets~List U8, unpack octets == prefix rev (unpack tail)
    match rev
        []        -> tail
        b :: rest -> finish rest (b :: tail)

export fn close w -> wire : w~Writer, wire~Bytes, stream wire 0 == buffered w ++ ones (padding w.carry)
    let octets = finish w.rev (pack_list w.carry)
    let wire = array.from_list octets
    have array.to_list_from_list octets
    have array.from_list_to_list wire
    have stream_list wire 0 octets
    have extend w.rev w.carry (ones (padding w.carry))
    wire
