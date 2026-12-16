# Which `-` is a sign (#657): after white space or an opening bracket, and
# glued to what follows. Every other `-` subtracts.
module signs

lemma holds
    ensures 5-1
lemma holds_holds
    ensures 5 - 1
lemma holds_2
    ensures f -1
lemma holds_3
    ensures f - 1
lemma holds_4
    ensures 2*-1
lemma holds_5
    ensures x - -1
lemma holds_6
    ensures [1,-2]
lemma holds_7
    ensures (-x)
lemma holds_8
    ensures (- x)
lemma holds_9
    ensures (-)
lemma holds_10
    ensures -f x
lemma holds_11
    ensures f -x.y
lemma holds_12
    ensures a
        -1
