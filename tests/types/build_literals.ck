module build_literals

# `[]`, `x :: xs` and `[x, y]` build any type with an instance of `Build`:
# the type expected decides it, or the other operand of `::`.

fn array -> r : r~Array Int
    [1, 2]

fn string c s -> r : c~Char, s~String, r~String
    c :: s

fn nested -> r : r~Array String
    [[c'a'], [], "bc"]

fn in_branch b xs -> r : b~Bool, xs~Bytes, r~Bytes
    if b then [] else 1 :: xs

fn in_lambda xs -> r : xs~List Int, r~List (Array Int)
    fmap (\x -> [x]) xs

fn generic x -> r : Build s, x~Seq.Elem s, r~s
    [x, x]

fn generic_at -> r : r~Bytes
    generic 7

record Block
    text~Bytes, len text == 2

fn refined x -> r : x~U8, r~Block
    Block [x, 1]

lemma compared
    ensures b"\x01\x02" == [1, 2] and [c'a'] == "a"
