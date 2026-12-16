module extra_arg_seq_elem

# A call given an argument too many, where the result's type is a
# sequence's element type that the arguments decide together: the
# sequence's type, and so its element type, is decided before the extra
# argument is applied.

fn first init xs -> r : Seq s, init~Seq.Elem s, xs~s, r~Seq.Elem s
    init

lemma first_extra_list
    ensures first 1 [2] [3] == 1

fn same x -> r : x~Nat, r~Nat
    x

# A function given where the sequence is.
lemma first_extra_function
    ensures first 1 same [2] == 1

# The sequence's type not known where the extra argument is: the literal
# makes the element type a number's, which is never a function.
lemma first_extra_in_lambda
    ensures (\ys -> first 1 ys [3]) [2] == 1

# The same where the lambda is bound by `let`.
fn by_let n -> r : n~Nat, r~Nat
    let f = \zs -> first 1 zs [3]
    f [n]
