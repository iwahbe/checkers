# A lemma's conclusion with a `forall` under `and`: the rest is a fact, and
# the `forall`'s variables can be filled in.
module forall_conjunct

lemma both p y : p~(Nat -> Bool), y~Nat
    ensures y < 100 and (forall t : t~Nat, p t implies t >= y)
    proof
        admit

lemma first p y : p~(Nat -> Bool), y~Nat
    ensures y < 100
    proof
        have both p y

lemma second p y z : p~(Nat -> Bool), y~Nat, z~Nat, p z
    ensures z >= y
    proof
        have both p y z

# Passed on to a precondition of the same shape.
fn needs p y : p~(Nat -> Bool), y~Nat, y < 100, each: (forall t : t~Nat, p t, t >= y)
    y

fn passes p y : p~(Nat -> Bool), y~Nat
    have both p y
    needs p y

# The `forall` itself is used only by name.
lemma not_by_name p y z : p~(Nat -> Bool), y~Nat, z~Nat, p z
    ensures z >= y
    proof
        have both p y
