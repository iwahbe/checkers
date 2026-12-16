module stack_overflow

# A lemma that recurses deeper than the stack holds is a runtime error of
# that lemma (E0261), not the end of `checkers`: the lemmas after it still
# run. `/` after the call keeps the recursion from becoming a loop.

fn deep n -> r : n~Nat, r~Nat
    if n == 0 then 0 else deep (n - 1) / 2

lemma deep_overflows_stack
    ensures deep 100000000 == 0
lemma deep_runs_after_overflow
    ensures deep 3 == 1
