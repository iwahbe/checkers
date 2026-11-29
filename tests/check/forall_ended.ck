module forall_ended

lemma guarded b : b~Bool, all: (forall x : x~Int, b, x == x)
    ensures True
