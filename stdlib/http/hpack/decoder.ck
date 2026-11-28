# HPACK field blocks, RFC 7541. Keep one context per connection direction.
module std.http.hpack.decoder

import std.http.hpack.table (Field, Table)
import std.http.hpack.wire (Reference, Add, Plain, Private)
import std.http.hpack.huffman (OutputLimit)
import std.http.hpack.integer
import std.bytes
import std.list

export record Context
    dynamic~Table
    maximum~U32
    required~U32, required <= maximum

# The initial HPACK table capacity is 4096 octets.
export fn initial -> c : c~Context
    Context (table.empty 4096) 4096 4096

# Apply an acknowledged SETTINGS_HEADER_TABLE_SIZE. Remember the lowest
# intervening value until the peer has signalled a sufficient reduction.
export fn settings c maximum -> u : c~Context, maximum~U32, u~Context
    let required = if c.required < maximum then c.required else maximum
    Context c.dynamic maximum required

export enum Indexing
    Indexed
    Incremental
    Without
    Never

export record Header
    field~Field
    indexing~Indexing

export enum Reason
    Integer cause : cause~integer.Failure
    Huffman cause : cause~huffman.Error
    MissingBytes
    BadIndex
    UnexpectedUpdate
    UpdateOrder
    SizeLimit
    MissingUpdate
    HeaderListLimit
    BlockLimit

export record Error src : src~ghost Bytes
    at~Nat, at <= len src
    reason~Reason

record Parsed src start : src~ghost Bytes, start~ghost Nat
    data~Bytes
    next~Nat, start < next, next <= len src

fn text src start limit -> r : src~Bytes, start~Nat, start <= len src, limit~Nat,
                               r~Result (Parsed src start) (Error src)
    match integer.read src start 127
        Err e -> Err (Error e.pos (Integer e.kind))
        Ok n  ->
            let end = n.next + n.value
            if end > len src
                Err (Error n.next MissingBytes)
            else if src[start] < 128 and n.value > limit
                Err (Error start HeaderListLimit)
            else
                let encoded = bytes.slice src n.next end
                if src[start] < 128
                    Ok (Parsed encoded end)
                else
                    match huffman.decode encoded limit
                        Err OutputLimit -> Err (Error start HeaderListLimit)
                        Err e           -> Err (Error start (Huffman e))
                        Ok s            -> Ok (Parsed s end)

record Step src start : src~ghost Bytes, start~ghost Nat
    header~Header
    next~Nat, start < next, next <= len src

fn value src start name at mode budget -> r : src~Bytes, start~Nat, name~Bytes, at~Nat,
                                              start < at, at <= len src, mode~Indexing, budget~Nat,
                                              r~Result (Step src start) (Error src)
    if 32 + len name > budget
        Err (Error start HeaderListLimit)
    else
        match text src at (budget - (32 + len name))
            Err e -> Err e
            Ok v  -> Ok (Step (Header (Field name v.data) mode) v.next)

fn literal src start t mode mask budget -> r : src~Bytes, start~Nat, start < len src, t~Table,
                                               mode~Indexing, mask~integer.Mask, budget~Nat,
                                               r~Result (Step src start) (Error src)
    match integer.read src start mask
        Err e -> Err (Error e.pos (Integer e.kind))
        Ok n  ->
            if n.value == 0
                match text src n.next budget
                    Err e   -> Err e
                    Ok name -> value src start name.data name.next mode budget
            else
                match wire.lookup t n.value
                    None   -> Err (Error start BadIndex)
                    Some f -> value src start f.name n.next mode budget

fn field src i t budget -> r : src~Bytes, i~Nat, i < len src, t~Table, budget~Nat,
                               r~Result (Step src i) (Error src)
    let tag = src[i]
    if tag >= 128
        match integer.read src i 127
            Err e -> Err (Error e.pos (Integer e.kind))
            Ok n  ->
                match wire.lookup t n.value
                    None   -> Err (Error i BadIndex)
                    Some f -> Ok (Step (Header f Indexed) n.next)
    else if tag >= 64
        literal src i t Incremental 63 budget
    else
        literal src i t (if tag >= 16 then Never else Without) 15 budget

export record Block
    context~Context
    headers~List Header

# RFC header-list size counts the same per-entry overhead as table size.
export transparent fn header_size hs -> n : hs~List Header, n~Nat
    match hs
        []        -> 0
        h :: rest -> table.cost h.field + header_size rest

fn finish rev tail -> hs : rev~List Header, tail~List Header, hs~List Header,
                           header_size hs == header_size rev + header_size tail, hs == list.reverse rev ++ tail
    match rev
        []        -> tail
        h :: rest ->
            have list.reverse_cons_append rest h tail
            finish rest (h :: tail)

export transparent fn valid src result maximum budget -> b : result~Result Block (Error src), maximum~U32,
                                                             src~ghost Bytes, budget~Nat, b~Bool
    match result
        Err _ -> True
        Ok v  -> header_size v.headers <= budget and v.context.maximum == maximum and
                 v.context.required == maximum and v.context.dynamic.capacity <= maximum

enum Updates
    Beginning
    OneUpdate
    Closed

fn walk src i c updates rev budget -> r : src~Bytes, i~Nat, i <= len src, c~Context,
                                          updates~Updates, rev~List Header, budget~Nat,
                                          r~Result Block (Error src), valid src r c.maximum (header_size rev + budget)
    decreasing len src - i
    if i < len src and src[i] >= 32 and src[i] < 64
        if updates == Closed
            Err (Error i UnexpectedUpdate)
        else
            match integer.read src i 31
                Err e -> Err (Error e.pos (Integer e.kind))
                Ok n  ->
                    if n.value > c.maximum
                        Err (Error i SizeLimit)
                    else if updates == OneUpdate and n.value < c.dynamic.capacity
                        Err (Error i UpdateOrder)
                    else if c.dynamic.capacity > c.required and n.value > c.required
                        Err (Error i MissingUpdate)
                    else
                        let t = table.resize c.dynamic n.value
                        let phase = if updates == Beginning then OneUpdate else Closed
                        walk src n.next (Context t c.maximum c.maximum) phase rev budget
    else if c.dynamic.capacity > c.required
        Err (Error i MissingUpdate)
    else if i == len src
        Ok (Block (Context c.dynamic c.maximum c.maximum) (finish rev []))
    else
        match field src i c.dynamic budget
            Err e -> Err e
            Ok s  ->
                let f = s.header.field
                let n = table.cost f
                if n > budget
                    Err (Error i HeaderListLimit)
                else
                    let t = if s.header.indexing == Incremental then table.insert c.dynamic f else c.dynamic
                    walk src s.next (Context t c.maximum c.maximum) Closed (s.header :: rev) (budget - n)

# Decode a complete block atomically. The caller supplies limits for
# compressed bytes and decoded header-list size (including overhead).
export fn decode c src wire_limit header_limit -> r : c~Context, src~Bytes, wire_limit~Nat, header_limit~Nat,
                                                      r~Result Block (Error src), valid src r c.maximum header_limit
    if len src > wire_limit then Err (Error 0 BlockLimit) else walk src 0 c Beginning [] header_limit

# Decoding a representation inside a block leaves the following bytes alone.
lemma string_read pre raw post limit : pre~Bytes, raw~Bytes, len raw <= 4294967295, post~Bytes, limit~Nat, len raw <= limit
    let encoded = wire.string raw
    let src = pre ++ encoded ++ post
    ensures text src (len pre) limit == Ok (Parsed raw (len pre + len encoded))
    proof
        let packed = huffman.encode raw
        if len packed < len raw
            let prefix = integer.write 128 127 (len packed)
            have integer.read_after_write pre (packed ++ post) 128 127 (len packed)
            have bytes.slice_append (pre ++ prefix) packed post
            have huffman.decode_after_encode raw limit
        else
            let prefix = integer.write 0 127 (len raw)
            have integer.read_after_write pre (raw ++ post) 0 127 (len raw)
            have bytes.slice_append (pre ++ prefix) raw post

lemma value_read pre post start name raw mode budget : pre~Bytes, post~Bytes, start~Nat, start < len pre,
                                                       name~Bytes, raw~Bytes, len raw <= 4294967295, mode~Indexing, budget~Nat, 32 + len name + len raw <= budget
    let encoded = wire.string raw
    let src = pre ++ encoded ++ post
    ensures value src start name (len pre) mode budget == Ok (Step (Header (Field name raw) mode) (len pre + len encoded))
    proof
        have string_read pre raw post (budget - (32 + len name))

lemma literal_read pre post t input tag mask mode n budget : pre~Bytes, post~Bytes, t~Table, input~wire.Input,
                                                             tag~U8, mask~integer.Mask, tag % (mask + 1) == 0, mode~Indexing, n~U32, budget~Nat,
                                                             table.cost input.field <= budget, n > 0 implies wire.found (wire.lookup t n) input.field True
    let encoded = wire.literal tag mask n input
    let src = pre ++ encoded ++ post
    ensures literal src (len pre) t mode mask budget == Ok (Step (Header input.field mode) (len pre + len encoded))
    proof
        let f = input.field
        let head = integer.write tag mask n
        let val = wire.string f.value
        if n == 0
            let name = wire.string f.name
            have integer.read_after_write pre (name ++ val ++ post) tag mask n
            have string_read (pre ++ head) f.name (val ++ post) budget
            have value_read (pre ++ head ++ name) post (len pre) f.name f.value mode budget
            have integer.read src (len pre) mask == Ok (integer.Read 0 (len pre + len head))
            have text src (len pre + len head) budget == Ok (Parsed f.name (len pre + len head + len name))
            have value src (len pre) f.name (len pre + len head + len name) mode budget == Ok (Step (Header f mode) (len pre + len encoded))
        else
            have integer.read_after_write pre (val ++ post) tag mask n
            have value_read (pre ++ head) post (len pre) f.name f.value mode budget
            have integer.read src (len pre) mask == Ok (integer.Read n (len pre + len head))
            match wire.lookup t n
                None       -> auto
                Some entry ->
                    have entry.name == f.name
                    have value src (len pre) entry.name (len pre + len head) mode budget == Ok (Step (Header f mode) (len pre + len encoded))

fn indexing form -> mode : form~wire.Form, mode~Indexing
    match form
        Reference _ -> Indexed
        Add _       -> Incremental
        Plain _     -> Without
        Private _   -> Never

lemma field_read pre post t input form budget : pre~Bytes, post~Bytes, t~Table, input~wire.Input,
                                                form~wire.Form, wire.usable t input form, budget~Nat, table.cost input.field <= budget
    let encoded = wire.emit form input
    let src = pre ++ encoded ++ post
    ensures field src (len pre) t budget == Ok (Step (Header input.field (indexing form)) (len pre + len encoded))
    proof
        match form
            Reference n -> have integer.read_after_write pre post 128 127 n
            Add n       ->
                have literal_read pre post t input 64 63 Incremental n budget
                have src[len pre] >= 64 and src[len pre] < 128
                have field src (len pre) t budget == literal src (len pre) t Incremental 63 budget
            Plain n     ->
                have literal_read pre post t input 0 15 Without n budget
                have src[len pre] >= 0 and src[len pre] < 16
                have field src (len pre) t budget == literal src (len pre) t Without 15 budget
            Private n   ->
                have literal_read pre post t input 16 15 Never n budget
                have src[len pre] >= 16 and src[len pre] < 32
                have field src (len pre) t budget == literal src (len pre) t Never 15 budget

export transparent fn preserves inputs hs -> ok : inputs~List wire.Input, hs~List Header, ok~Bool
    match (inputs, hs)
        ([], [])               -> True
        (x :: rest, h :: tail) -> h.field == x.field and (h.indexing == Never) == x.sensitive and preserves rest tail
        _                      -> False

fn expected t inputs -> hs : t~Table, inputs~List wire.Input, hs~List Header, preserves inputs hs
    match inputs
        []        -> []
        x :: rest ->
            let form = wire.choose t x
            have policy t x form
            Header x.field (indexing form) :: expected (wire.after t x form) rest

lemma policy t x form : t~Table, x~wire.Input, form~wire.Form, wire.usable t x form
    ensures (indexing form == Never) == x.sensitive
    proof
        match form
            Reference _ -> auto
            Add _       -> auto
            Plain _     -> auto
            Private _   -> auto

lemma updated t x form : t~Table, x~wire.Input, form~wire.Form
    ensures (if indexing form == Incremental then table.insert t x.field else t) == wire.after t x form
    proof
        match form
            Reference _ -> auto
            Add _       -> auto
            Plain _     -> auto
            Private _   -> auto

lemma walk_fields pre c phase inputs rev budget : pre~Bytes, c~Context, c.dynamic.capacity <= c.required,
                                                  phase~Updates, inputs~List wire.Input, rev~List Header, budget~Nat, wire.list_size inputs <= budget
    let t = c.dynamic
    let src = pre ++ wire.payload t inputs
    let next = Context (wire.ending t inputs) c.maximum c.maximum
    ensures walk src (len pre) c phase rev budget == Ok (Block next (list.reverse rev ++ expected t inputs))
    proof
        match inputs
            []        -> auto
            x :: rest ->
                let form = wire.choose t x
                let data = wire.emit form x
                let u = wire.after t x form
                let h = Header x.field (indexing form)
                let cost = table.cost x.field
                let post = wire.payload u rest
                have field_read pre post t x form budget
                have src[len pre] == data[0]
                have field src (len pre) t budget == Ok (Step h (len pre + len data))
                have updated t x form
                have walk src (len pre) c phase rev budget == walk src (len pre + len data) (Context u c.maximum c.maximum) Closed (h :: rev) (budget - cost)
                have walk_fields (pre ++ data) (Context u c.maximum c.maximum) Closed rest (h :: rev) (budget - cost)
                have list.reverse_cons_append rev h (expected u rest)

lemma walk_update pre post c phase n budget : pre~Bytes, post~Bytes, c~Context, phase~Updates, phase != Closed,
                                              n~U32, n <= c.maximum, c.dynamic.capacity > c.required implies n <= c.required,
                                              phase == OneUpdate implies n >= c.dynamic.capacity, budget~Nat
    let data = wire.size_update n
    let src = pre ++ data ++ post
    let next = Context (table.resize c.dynamic n) c.maximum c.maximum
    ensures walk src (len pre) c phase [] budget == walk src (len pre + len data) next (if phase == Beginning then OneUpdate else Closed) [] budget
    proof
        have integer.read_after_write pre post 32 31 n
        have src[len pre] >= 32 and src[len pre] < 64

# The peer applies size updates before accepting fields, even on an empty block.
lemma read_written c inputs wire_limit limit : c~Context, inputs~List wire.Input, wire_limit~Nat, limit~Nat,
                                               wire.list_size inputs <= limit, len (wire.write c.dynamic c.maximum c.required inputs).data <= wire_limit
    let s = wire.start c.dynamic c.maximum c.required
    let out = wire.write c.dynamic c.maximum c.required inputs
    ensures decode c out.data wire_limit limit == Ok (Block (Context out.dynamic c.maximum c.maximum) (expected s.dynamic inputs))
    proof
        let tail = wire.payload s.dynamic inputs
        if c.dynamic.capacity > c.required and c.required < c.maximum
            let lo = wire.size_update c.required
            let hi = wire.size_update c.maximum
            let mid = Context (table.resize c.dynamic c.required) c.maximum c.maximum
            have walk_update b"" (hi ++ tail) c Beginning c.required limit
            have walk_update lo tail mid OneUpdate c.maximum limit
            have walk_fields (lo ++ hi) (Context s.dynamic c.maximum c.maximum) Closed inputs [] limit
        else if c.dynamic.capacity != c.maximum
            have walk_update b"" tail c Beginning c.maximum limit
            have walk_fields s.updates (Context s.dynamic c.maximum c.maximum) OneUpdate inputs [] limit
        else
            have walk_fields b"" c Beginning inputs [] limit

export transparent fn recovered src result next inputs -> ok : src~ghost Bytes, result~Result Block (Error src),
                                                               next~Context, inputs~List wire.Input, ok~Bool
    match result
        Err _ -> False
        Ok b  -> b.context == next and preserves inputs b.headers

export lemma decode_written c inputs wire_limit limit : c~Context, inputs~List wire.Input, wire_limit~Nat, limit~Nat,
                                                        wire.list_size inputs <= limit, len (wire.write c.dynamic c.maximum c.required inputs).data <= wire_limit
    let out = wire.write c.dynamic c.maximum c.required inputs
    ensures recovered out.data (decode c out.data wire_limit limit) (Context out.dynamic c.maximum c.maximum) inputs
    proof
        have read_written c inputs wire_limit limit
