# Prefixed integers (RFC 7541 §5.1). Each successful read advances
# within the original block. Error offsets may point one past its end.
module std.http.hpack.integer
import std.array

export enum Failure
    Truncated
    IntegerLimit

export record Fault src : src~ghost Bytes
    pos~Nat, pos <= len src
    kind~Failure

export record Read src start : src~ghost Bytes, start~ghost Nat
    value~U32
    next~Nat, start < next, next <= len src

# Mathematical value of base-128 digits in [i, end), least significant
# first. The high bit marks continuation and has no numeric weight.
export transparent fn digits src i end -> n : src~Bytes, i~Nat, end~Nat, i <= end, end <= len src, n~Nat
    decreasing end - i
    if i == end then 0 else src[i] % 128 + 128 * digits src (i + 1) end

# All preceding digits have the continuation bit and the last one does not.
export transparent fn terminated src i end -> b : src~Bytes, i~Nat, end~Nat, i <= end, end <= len src, b~Bool
    decreasing end - i
    if i == end then False else if src[i] < 128 then i + 1 == end else terminated src (i + 1) end

fn suffix_value src start i acc scale result -> b : src~Bytes, start~Nat, i~Nat, i <= len src,
                                                    acc~U32, scale~Nat, result~Result (Read src start) (Fault src), b~Bool
    match result
        Err _ -> True
        Ok v  -> i < v.next and terminated src i v.next and v.value == acc + scale * digits src i v.next

# Continue the little-endian base-128 suffix. Bound both its byte count
# and its numeric value, including redundant groups with zero payload.
fn suffix src start i acc scale fuel -> r : src~Bytes, start~Nat, i~Nat, start < i, i <= len src,
                                            acc~U32, scale~Nat, fuel~Nat,
                                            r~Result (Read src start) (Fault src), suffix_value src start i acc scale r
    decreasing fuel
    if i == len src
        Err (Fault i Truncated)
    else if fuel == 0
        Err (Fault i IntegerLimit)
    else
        let octet = src[i]
        let value = acc + (octet % 128) * scale
        if value > 4294967295
            Err (Fault i IntegerLimit)
        else if octet < 128
            Ok (Read value (i + 1))
        else
            suffix src start (i + 1) value (scale * 128) (fuel - 1)

# The prefix mask is one of the four widths used by HPACK.
export type Mask = n~Nat, n == 15 or n == 31 or n == 63 or n == 127

export transparent fn correct src start mask result -> b : src~Bytes, start~Nat, mask~Mask,
                                                           result~Result (Read src start) (Fault src), b~Bool
    match result
        Err _ -> True
        Ok v  ->
            let low = src[start] % (mask + 1)
            if low < mask then v.value == low and v.next == start + 1 else terminated src (start + 1) v.next and v.value == mask + digits src (start + 1) v.next

export fn read src start mask -> r : src~Bytes, start~Nat, start <= len src, mask~Mask,
                                     r~Result (Read src start) (Fault src), correct src start mask r
    if start == len src
        Err (Fault start Truncated)
    else
        let low = src[start] % (mask + 1)
        if low < mask then Ok (Read low (start + 1)) else suffix src start (start + 1) mask 1 5

# Appendix C.1.2: the sentinel plus two base-128 digits.
check read b"\x1f\x9a\x0a" 0 31 == Ok (Read 1337 3)

# A singleton octet with the facts its users need at concatenation sites.
export fn byte n -> b : n~U8, b~Bytes, len b == 1, b[0] == n
    have array.from_list_cons n [] 0
    array.from_list [n]

fn groups n -> k : n~U32, k~Nat, k > 0
    decreasing n
    if n < 128 then 1 else 1 + groups (n / 128)

fn tail_bytes n -> wire : n~U32, wire~Bytes, len wire == groups n
    decreasing n
    if n < 128 then byte n else byte (128 + n % 128) ++ tail_bytes (n / 128)

export fn write tag mask value -> wire : tag~U8, mask~Mask, tag % (mask + 1) == 0, value~U32,
                                         wire~Bytes, len wire > 0, wire[0] == tag + (if value < mask then value else mask)
    if value < mask then byte (tag + value) else byte (tag + mask) ++ tail_bytes (value - mask)

lemma read_tail src start pos n acc scale fuel : src~Bytes, start~Nat, pos~Nat, start < pos, n~U32,
                                                 acc~U32, scale~Nat, fuel~Nat, groups n <= fuel,
                                                 acc + scale * n <= 4294967295, pos + groups n <= len src,
                                                 chunk: forall j : j~Nat, j < groups n, src[pos + j] == (tail_bytes n)[j]
    ensures suffix src start pos acc scale fuel == Ok (Read (acc + scale * n) (pos + groups n))
    proof
        decreasing n
        have chunk 0
        if n < 128
            auto
        else
            let lo = n % 128
            let hi = n / 128
            have n == lo + 128 * hi
            have (acc + lo * scale) + (scale * 128) * hi == acc + scale * n
            have src[pos] == 128 + lo
            have src[pos] % 128 == lo
            have acc + lo * scale <= 4294967295
            have fuel > 0
            have pos < len src
            have suffix src start pos acc scale fuel == suffix src start (pos + 1) (acc + lo * scale) (scale * 128) (fuel - 1)
            have tail_chunk src pos n
            have read_tail src start (pos + 1) hi (acc + lo * scale) (scale * 128) (fuel - 1)

lemma tail_chunk src pos n : src~Bytes, pos~Nat, n~U32, n >= 128, pos + groups n <= len src,
                             chunk: forall j : j~Nat, j < groups n, src[pos + j] == (tail_bytes n)[j]
    ensures forall j : j~Nat, j < groups (n / 128), src[pos + 1 + j] == (tail_bytes (n / 128))[j]
    proof
        have chunk (1 + j)

lemma five n : n~U32
    ensures groups n <= 5
    proof
        let a = n / 128
        let b = a / 128
        let c = b / 128
        let d = c / 128
        have d < 128
        have groups d == 1
        have groups c <= 2
        have groups b <= 3
        have groups a <= 4

export lemma read_after_write pre post tag mask n : pre~Bytes, post~Bytes, tag~U8, mask~Mask,
                                                    tag % (mask + 1) == 0, n~U32
    let wire = write tag mask n
    let src = pre ++ wire ++ post
    ensures read src (len pre) mask == Ok (Read n (len pre + len wire))
    proof
        if n < mask
            have src[len pre] == tag + n
        else
            have src[len pre] == tag + mask
            have src[len pre] % (mask + 1) == mask
            have len wire == 1 + groups (n - mask)
            have read src (len pre) mask == suffix src (len pre) (len pre + 1) mask 1 5
            have five (n - mask)
            have read_tail src (len pre) (len pre + 1) (n - mask) mask 1 5
