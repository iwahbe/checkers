# Representation selection and serialization for RFC 7541.
module std.http.hpack.wire

import std.http.hpack.table (Table, Field)
import std.http.hpack.static_table
import std.http.hpack.integer
import std.http.hpack.huffman
import std.bytes

export record Input
    field~Field, len field.name <= 4294967295, len field.value <= 4294967295
    sensitive~Bool

export fn lookup t n -> r : t~Table, n~Nat, r~Option Field
    if n == 0 then None else if n <= 61 then Some (static_table.get n) else table.lookup t.fields (n - 62)

fn matches f wanted name_only -> b : f~Field, wanted~Field, name_only~Bool, b~Bool
    if name_only then f.name == wanted.name else f == wanted

export transparent fn found result f name_only -> ok : result~Option Field, f~Field, name_only~Bool, ok~Bool
    match result
        None   -> False
        Some v -> if name_only then v.name == f.name else v == f

fn find_static f name_only i -> n : f~Field, name_only~Bool, i~Nat, i >= 1, i <= 62, n~Nat, n <= 61,
                                    n > 0 implies found (Some (static_table.get n)) f name_only
    decreasing 62 - i
    if i == 62 then 0 else if matches (static_table.get i) f name_only then i else find_static f name_only (i + 1)

# Search newest first. Carry the wire index forward to keep stack use
# independent of the negotiated table capacity.
fn find_dynamic fs f name_only i -> n : fs~List Field, f~Field, name_only~Bool, i~Nat, i >= 62,
                                        n~U32, n > 0 implies n >= i and found (table.lookup fs (n - i)) f name_only
    match fs
        []        -> 0
        v :: rest ->
            if i > 4294967295 then 0 else if matches v f name_only then i else find_dynamic rest f name_only (i + 1)

fn find t f name_only -> n : t~Table, f~Field, name_only~Bool, n~U32, n > 0 implies found (lookup t n) f name_only
    let s = find_static f name_only 1
    if s > 0 then s else find_dynamic t.fields f name_only 62

export enum Form
    Reference index : index~U32, index >= 1
    Add name        : name~U32
    Plain name      : name~U32
    Private name    : name~U32

export transparent fn usable t input form -> ok : t~Table, input~Input, form~Form, ok~Bool
    match form
        Reference n -> not input.sensitive and lookup t n == Some input.field
        Add n       -> not input.sensitive and (n == 0 or found (lookup t n) input.field True)
        Plain n     -> not input.sensitive and (n == 0 or found (lookup t n) input.field True)
        Private n   -> input.sensitive and (n == 0 or found (lookup t n) input.field True)

export fn choose t input -> form : t~Table, input~Input, form~Form, usable t input form
    let f = input.field
    if input.sensitive
        Private (find t f True)
    else
        let exact = find t f False
        if exact > 0
            Reference exact
        else
            let name = find t f True
            if table.cost f <= t.capacity then Add name else Plain name

# RFC 7541 §5.2 permits either string form. Use Huffman when it saves bytes.
export transparent fn string src -> wire : src~Bytes, len src <= 4294967295, wire~Bytes, len wire > 0
    let packed = huffman.encode src
    if len packed < len src then integer.write 128 127 (len packed) ++ packed else integer.write 0 127 (len src) ++ src

export transparent fn literal tag mask n input -> wire : tag~U8, mask~integer.Mask, tag % (mask + 1) == 0,
                                                         n~U32, input~Input, wire~Bytes, len wire > 0,
                                                         wire[0] == tag + (if n < mask then n else mask)
    let prefix = integer.write tag mask n
    let value = string input.field.value
    if n == 0 then prefix ++ string input.field.name ++ value else prefix ++ value

export transparent fn emit form input -> wire : form~Form, input~Input, wire~Bytes, len wire > 0,
                                                wire[0] < 32 or wire[0] >= 64
    match form
        Reference n -> integer.write 128 127 n
        Add n       -> literal 64 63 n input
        Plain n     -> literal 0 15 n input
        Private n   -> literal 16 15 n input

export transparent fn after t input form -> next : t~Table, input~Input, form~Form, next~Table, next.capacity == t.capacity
    match form
        Add _ -> table.insert t input.field
        _     -> t

export transparent fn list_size inputs -> n : inputs~List Input, n~Nat
    match inputs
        []        -> 0
        x :: rest -> table.cost x.field + list_size rest

# A specification of the wire segments and peer table after the block.
export transparent fn payload t inputs -> data : t~Table, inputs~List Input, data~Bytes
    match inputs
        []        -> b""
        x :: rest ->
            let form = choose t x
            emit form x ++ payload (after t x form) rest

export transparent fn ending t inputs -> next : t~Table, inputs~List Input, next~Table, next.capacity == t.capacity
    match inputs
        []        -> t
        x :: rest -> ending (after t x (choose t x)) rest

fn prefix rev -> data : rev~List Bytes, data~Bytes
    match rev
        []        -> b""
        x :: rest -> prefix rest ++ x

# Reverse the segments into wire order and copy into the result once.
fn assemble rev tail -> data : rev~List Bytes, tail~List Bytes, data~Bytes,
                               data == prefix rev ++ bytes.concat tail
    match rev
        []        -> bytes.concat tail
        x :: rest ->
            have bytes.concat_cons x tail
            assemble rest (x :: tail)

export record Written
    data~Bytes
    dynamic~Table

fn collect t inputs rev -> out : t~Table, inputs~List Input, rev~List Bytes, out~Written,
                                 out.data == prefix rev ++ payload t inputs, out.dynamic == ending t inputs
    match inputs
        []        ->
            have bytes.concat_nil
            Written (assemble rev []) t
        x :: rest ->
            let form = choose t x
            collect (after t x form) rest (emit form x :: rev)

export transparent fn size_update n -> data : n~U32, data~Bytes, len data > 0, data[0] >= 32, data[0] < 64
    integer.write 32 31 n

export record Start
    updates~Bytes
    dynamic~Table

# A pending low water mark must be signalled before a subsequent increase.
export transparent fn start t maximum required -> s : t~Table, maximum~U32, required~U32, required <= maximum,
                                                      s~Start, s.dynamic.capacity == maximum
    if t.capacity > required and required < maximum
        Start (size_update required ++ size_update maximum) (table.resize (table.resize t required) maximum)
    else if t.capacity != maximum
        Start (size_update maximum) (table.resize t maximum)
    else
        Start b"" t

export fn write t maximum required inputs -> out : t~Table, maximum~U32, required~U32, required <= maximum,
                                                   inputs~List Input, out~Written,
                                                   out.data == (start t maximum required).updates ++ payload (start t maximum required).dynamic inputs,
                                                   out.dynamic == ending (start t maximum required).dynamic inputs
    let s = start t maximum required
    collect s.dynamic inputs [s.updates]
