# A counterexample's strings are as long as the facts in scope say, wherever
# a string is and wherever its length is: in a list, a record, a tuple or a
# view, with the length only in the definition of a recursive function, or
# in a size. Two strings the facts say differ are shown different, and every
# string is one a program can build: UTF-8.
module string_in_value_counterexample

record Named
    name~String
    count~Nat

fn total xs -> r : xs~List String, r~Nat
    match xs
        []        -> 0
        x :: rest -> 1 + len x + total rest

fn named xs -> r : xs~List Named, r~Nat
    match xs
        []        -> 0
        x :: rest -> len x.name + x.count + named rest

fn paired xs -> r : xs~List (a, String), r~Nat
    match xs
        []             -> 0
        (_, x) :: rest -> len x + paired rest

fn viewed xs -> r : xs~List (View String), r~Nat
    match xs
        []        -> 0
        x :: rest -> 1 + len x + viewed rest

lemma in_list xs : xs~List String, len xs == 1, total xs > 3
    ensures False

lemma in_record xs : xs~List Named, len xs == 1, named xs == 5
    ensures False

lemma in_tuple xs : xs~List (Int, String), len xs == 1, paired xs == 4
    ensures False

lemma in_view xs : xs~List (View String), len xs == 1, viewed xs == 4
    ensures False

lemma in_size xs ys : xs~List String, ys~List String, size xs < size ys, len xs == 2, len ys == 1
    ensures False

lemma different xs ys : xs~List String, ys~List String, len xs == 1, len ys == 1, total xs == 3, total ys == 3, xs != ys
    ensures False

# No string of as many bytes as characters is one: 2 characters in 5 bytes.
lemma not_ascii xs s : xs~List String, s~String, xs == [s], total xs == 3, len s.bytes == 5
    ensures False

# No string begins with a byte that continues a character, though the prover
# can't tell.
lemma continues s : s~String, len s.bytes > 0, s.bytes[0] == 128
    ensures False
