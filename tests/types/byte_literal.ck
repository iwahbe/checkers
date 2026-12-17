module byte_literal

# `'x'` is a `U8` literal and `c'x'` a `Char` literal (#509); both mix freely
# with `Nat` (#528).

fn shout s -> r : s~String, r~String
    s ++ "!"

fn next b -> n : b~U8, n~Nat
    b + 1

lemma next_takes_byte
    ensures next 'a' == 98
lemma byte_plus_large_nat
    ensures 'a' + 1000 == 1097
lemma char_plus_nat
    ensures c'a' + 1 == 98
lemma char_list_equal
    ensures [c'é'] == [c'é']

fn wrong -> r : r~String
    shout 'a'

fn also_wrong -> r : r~String
    shout c'a'
