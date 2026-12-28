# Which `-` is a sign (#657): after white space or an opening bracket, and
# glued to what follows. Every other `-` subtracts.
module signs

lemma minus_unspaced
    ensures 5-1
lemma minus_spaced
    ensures 5 - 1
lemma negative_argument
    ensures f -1
lemma minus_after_name
    ensures f - 1
lemma times_negative
    ensures 2*-1
lemma minus_negative
    ensures x - -1
lemma negative_in_list
    ensures [1,-2]
lemma negated_in_parens
    ensures (-x)
lemma negated_spaced_in_parens
    ensures (- x)
lemma minus_operator_section
    ensures (-)
lemma negated_application
    ensures -f x
lemma negated_field_argument
    ensures f -x.y
lemma minus_on_next_line
    ensures a
        -1
