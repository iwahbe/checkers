# RFC 7541 §4. Entries are stored newest first. The cached byte count
# always equals the RFC accounting cost, including the 32-byte overhead.
module std.http.hpack.table
import std.list

export record Field
    name~Bytes
    value~Bytes

export transparent fn cost field -> n : field~Field, n~Nat, n >= 32
    32 + len field.name + len field.value

export transparent fn size fields -> n : fields~List Field, n~Nat
    match fields
        []        -> 0
        f :: rest -> cost f + size rest

export record Table
    capacity~U32
    fields~List Field, size fields <= capacity
    used~Nat, used == size fields

export fn empty capacity -> t : capacity~U32, t~Table, t.capacity == capacity, t.used == 0
    Table capacity [] 0

# Specification of eviction: keep exactly the newest entries through
# the last one that fits, stopping at the first that would overflow.
export transparent fn retained original budget kept -> b : original~List Field, budget~Nat, kept~List Field, b~Bool
    match original
        []        -> kept == []
        f :: rest ->
            if cost f > budget
                kept == []
            else
                match kept
                    []        -> False
                    x :: tail -> x == f and retained rest (budget - cost f) tail

lemma retain_all fields budget : fields~List Field, budget~Nat, size fields <= budget
    ensures retained fields budget fields
    proof
        match fields
            []        -> auto
            f :: rest -> have retain_all rest (budget - cost f)

# Eviction keeps the longest prefix whose entries fit.
fn keep fields budget -> kept : fields~List Field, budget~Nat, kept~List Field, size kept <= budget, retained fields budget kept
    match fields
        []        -> []
        f :: rest ->
            let n = cost f
            if n > budget then [] else f :: keep rest (budget - n)

export fn resize t capacity -> u : t~Table, capacity~U32, u~Table, u.capacity == capacity, retained t.fields capacity u.fields
    if t.used <= capacity
        have retain_all t.fields capacity
        Table capacity t.fields t.used
    else
        let fields = keep t.fields capacity
        Table capacity fields (size fields)

export fn insert t f -> u : t~Table, f~Field, u~Table, u.capacity == t.capacity,
                            retained (f :: t.fields) t.capacity u.fields
    let n = cost f
    if n > t.capacity
        empty t.capacity
    else if t.used + n <= t.capacity
        have retain_all t.fields (t.capacity - n)
        Table t.capacity (f :: t.fields) (n + t.used)
    else
        let kept = keep t.fields (t.capacity - n)
        Table t.capacity (f :: kept) (n + size kept)

export fn lookup fields index -> r : fields~List Field, index~Nat, r~Option Field,
                                     r == list.head (list.drop index fields), (r == None) == (index >= list.length fields)
    match fields
        []        -> None
        f :: rest -> if index == 0 then Some f else lookup rest (index - 1)
