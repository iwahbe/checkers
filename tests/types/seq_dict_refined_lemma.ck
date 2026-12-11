module seq_dict_refined_lemma

# Generic in the sequence: each takes a `Seq` dictionary.
fn walk xs -> r : Seq s, xs~s, r~List (Seq.Elem s)
    match xs
        []        -> []
        x :: rest -> x :: walk rest

fn count xs -> r : Seq s, xs~s, r~Nat
    match xs
        []        -> 0
        _ :: rest -> 1 + count rest

# Its `count` takes `Seq (List (Seq.Elem (Array a)))`.
lemma count_walk xs : xs~Array a
    ensures count (walk xs) == len xs
    proof
        admit

fn by_let b -> r : b~Bytes, r~List U8
    walk b

# Here `count` takes `Seq (List U8)`: at `Bytes`, the lemma's dictionary.
lemma at_bytes b : b~Bytes
    ensures count (by_let b) == len b
    proof
        have by_let b == walk b
        have count_walk b
