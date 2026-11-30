# A `forall` brought in with `have` is given at a `forall` goal's fresh values.
module forall_goal

lemma at_least p y : p~(Nat -> Bool), y~Nat, each: (forall t : t~Nat, p t, t >= y)
    ensures forall t : t~Nat, p t implies t >= y
    proof
        have each t

# The goal's variables are in scope by name.
lemma whole p y : p~(Nat -> Bool), y~Nat, each: (forall t : t~Nat, p t, t >= y)
    ensures forall t : t~Nat, p t implies t >= y
    proof
        have at_least p y

lemma by_and p y : p~(Nat -> Bool), y~Nat, y < 3, each: (forall t : t~Nat, p t, t >= y)
    ensures y < 3 and (forall t : t~Nat, p t implies t >= y)
    proof
        have at_least p y

lemma by_or p y : p~(Nat -> Bool), y~Nat, each: (forall t : t~Nat, p t, t >= y)
    ensures y > 3 or (forall t : t~Nat, p t implies t >= y)
    proof
        have at_least p y

lemma by_implies p y : p~(Nat -> Bool), y~Nat, each: (forall t : t~Nat, p t, t >= y)
    ensures y > 3 implies (forall t : t~Nat, p t implies t >= y)
    proof
        have at_least p y

# Each `forall` at its own values.
lemma two p y : p~(Nat -> Bool), y~Nat, each: (forall t : t~Nat, p t, t >= y)
    ensures (forall t : t~Nat, p t implies t >= y) and (forall u : u~Nat, p u implies u + 1 > y)
    proof
        have at_least p y

# Not what the fact says.
lemma wrong p y : p~(Nat -> Bool), y~Nat, each: (forall t : t~Nat, p t, t >= y)
    ensures y < 3 and (forall t : t~Nat, p t implies t > y)
    proof
        have at_least p y
