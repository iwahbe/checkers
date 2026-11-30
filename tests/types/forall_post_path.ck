module forall_post_path

# A call's postcondition holds where its preconditions do. A `forall`
# precondition is proved at the call, not given to Z3, so the postcondition
# holds only where the call is reached: in the branch it is written in.

fn f k -> r : k~Int, zero: (forall x : x~Int, x + k == x), r~Int, r == 0
    have zero 0
    k

# In the branch the call is written in, its postcondition holds.
fn in_branch k -> r : k~Int, r~Int, r == 0
    if k == 0 then f k else 0

# In the other branch, it doesn't.
fn by_let k -> r : k~Int, r~Int, r == 0
    let y = if k == 0 then f k else 5
    if k == 0 then y else k + y - 5

lemma in_goal k : k~Int
    ensures if k == 0 then f k == 0 else False
    proof
        auto

# Nor where a reflected body is unfolded at an argument that doesn't reach it.
fn walk k -> r : k~Int, r~Int
    if k == 0 then f k else 5

lemma by_body k : k~Int
    ensures walk k == 0
    proof
        auto

# A function passing its own `forall` on: the calls in its body are reached
# where a call of it is, so their postconditions hold there.
fn pass_on k -> r : k~Int, zero: (forall x : x~Int, x + k == x), r~Int
    f k

fn through k -> r : k~Int, zero: (forall x : x~Int, x + k == x), r~Int, r == 0
    pass_on k

# Two calls deep.
fn twice k -> r : k~Int, zero: (forall x : x~Int, x + k == x), r~Int
    pass_on k + 1

fn through_twice k -> r : k~Int, zero: (forall x : x~Int, x + k == x), r~Int, r == 1
    twice k

# Not where the call of it isn't reached.
fn by_let_through k -> r : k~Int, r~Int, r == 0
    let y = if k == 0 then pass_on k else 5
    if k == 0 then y else k + y - 5
