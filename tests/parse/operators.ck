module operators

lemma operator_as_function
    ensures (+) 1 2 == 1 + 2
lemma section_both_sides
    ensures map (+ 1) xs == map (1 +) xs
lemma dollar_right_assoc
    ensures f $ g $ h x
lemma composition_applied
    ensures (f . g) x == f (g x)
lemma product_before_sum
    ensures a * b + c * d == (a * b) + (c * d)
lemma cons_right_assoc
    ensures x :: y :: zs == x :: (y :: zs)
lemma logical_precedence
    ensures a and b or c implies d
lemma negated_product
    ensures -x * y
lemma negated_argument
    ensures f -1
lemma not_comparison
    ensures not (a < b)

# Glued `.`/`[` vs spaced (#526)
lemma glued_field_spaced_call
    ensures v.stop == len src
lemma qualified_call
    ensures decimal.scan_json src i
lemma glued_index_argument
    ensures Some src[i]
lemma spaced_list_argument
    ensures f [i]
lemma field_of_parenthesized
    ensures (f x).value
lemma bytes_literal_index
    ensures b"abc"[0] == 'a'
lemma append_chain
    ensures xs ++ [1, 2] ++ []
lemma tuple_literal
    ensures (1, "two", c'3')
lemma unit_value
    ensures ()
