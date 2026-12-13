module class_type_matched

fn need x xs -> r : x~Nat, xs~List U8, r~Bool
    True

# `take 1 bs` is a `Seq.Piece (List U8)`, a `List U8`: its rest's elements
# are `U8`, whatever the first element's use asks of it first.
fn by_match bs : bs~List U8, 1 <= len bs
    match take 1 bs
        a :: more -> need (a + 1) more
        []        -> False

fn by_let bs : bs~List U8, 1 <= len bs
    let h = take 1 bs
    match h
        a :: more -> need (a + 1) more
        []        -> False
