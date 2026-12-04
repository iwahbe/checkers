# A chain of `let`s, each calling `step` on two fields of the one before:
# each `let` is in the prover's query once, so the query grows with the
# chain, not doubling at each step.
module let_chain_query

record R
    items~List Nat
    left~Nat

fn step xs budget -> r : xs~List Nat, budget~Nat, r~R, r.left <= budget
    R xs budget

fn need left budget -> r : left~Nat, budget~Nat, left <= budget, r~Nat
    left

export fn chain xs budget -> r : xs~List Nat, budget~Nat, r~Nat
    let r0 = step xs budget
    let r1 = step (r0.items ++ [1]) r0.left
    let r2 = step (r1.items ++ [2]) r1.left
    let r3 = step (r2.items ++ [3]) r2.left
    let r4 = step (r3.items ++ [4]) r3.left
    let r5 = step (r4.items ++ [5]) r4.left
    let r6 = step (r5.items ++ [6]) r5.left
    let r7 = step (r6.items ++ [7]) r6.left
    let r8 = step (r7.items ++ [8]) r7.left
    let r9 = step (r8.items ++ [9]) r8.left
    let r10 = step (r9.items ++ [10]) r9.left
    let r11 = step (r10.items ++ [11]) r10.left
    let r12 = step (r11.items ++ [12]) r11.left
    let r13 = step (r12.items ++ [13]) r12.left
    let r14 = step (r13.items ++ [14]) r13.left
    let r15 = step (r14.items ++ [15]) r14.left
    let r16 = step (r15.items ++ [16]) r15.left
    let r17 = step (r16.items ++ [17]) r16.left
    let r18 = step (r17.items ++ [18]) r17.left
    let r19 = step (r18.items ++ [19]) r18.left
    need r19.left budget
