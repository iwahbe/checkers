module forall_refined_renamed

# A `forall` fact's variable, renamed past a local of its name, is named
# alike in its refinement.
lemma same f k : f~(Int -> Bool), k~Int, h: forall k : k~(k~Int, k < 0), f k
    ensures f k
