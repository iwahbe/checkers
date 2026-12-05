module extra_arg_seq_elem

# A call given an argument too many, where the result's type is a
# sequence's element type that the arguments decide together: the
# sequence's type, and so its element type, is decided before the extra
# argument is applied.

fn first init xs -> r : Seq s, init~Seq.Elem s, xs~s, r~Seq.Elem s
    init

check first 1 [2] [3] == 1

fn same x -> r : x~Nat, r~Nat
    x

# A function given where the sequence is.
check first 1 same [2] == 1

# The sequence's type not known where the extra argument is.
check (\ys -> first 1 ys [3]) [2] == 1
