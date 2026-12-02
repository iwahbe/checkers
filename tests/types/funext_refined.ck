# `funext` at a refined type: functions are compared at every value of
# their parameter's representation, so two functions equal at every `Nat`
# may differ.
module funext_refined

fn ident x -> r : x~Nat, r~Int
    x

fn clamp x -> r : x~Nat, r~Int
    if x > 0 then x else 0

lemma same_on_nat u : u~Unit
    ensures forall x : x~Nat, ident x == clamp x

lemma by_funext u : u~Unit
    ensures False
    proof
        have same_on_nat ()
        have funext ident clamp

# They differ at `-1`.
lemma differ u : u~Unit
    ensures ident != clamp

# A lemma that uses `funext` at its own `a`: it can't be used at a refined
# `a` either.
lemma wrapped k1 k2 : k1~(a -> b), k2~(a -> b), same: forall x : x~a, k1 x == k2 x
    ensures Some k1 == Some k2
    proof
        have funext k1 k2

lemma by_wrapped u : u~Unit
    ensures False
    proof
        have same_on_nat ()
        have wrapped ident clamp

lemma by_bind_ext mx : mx~Option Nat
    ensures bind mx (\x -> Some (ident x)) == bind mx (\x -> Some (clamp x))
    proof
        have same_on_nat ()
        have bind_ext mx (\x -> Some (ident x)) (\x -> Some (clamp x))

# A type with no refinement in it is fine.
fn plus x -> r : x~Int, r~Int
    x + 0

fn same x -> r : x~Int, r~Int
    x

lemma at_int u : u~Unit
    ensures Some plus == Some same
    proof
        have wrapped plus same

# A lemma whose `forall` isn't used extensionally is fine at any type.
lemma pointwise k1 k2 y : k1~(a -> b), k2~(a -> b), y~a, same: forall x : x~a, k1 x == k2 x
    ensures k1 y == k2 y
    proof
        have same y

lemma at_nat u : u~Unit
    ensures ident 3 == clamp 3
    proof
        have same_on_nat ()
        have pointwise ident clamp 3

# A refined part makes a type refined.
lemma by_option k1 k2 : k1~(Option Nat -> Int), k2~(Option Nat -> Int), same: forall x : x~Option Nat, k1 x == k2 x
    ensures k1 == k2
    proof
        have funext k1 k2

# Without a premise over `a`, a lemma using `funext` at its `a` concludes
# what holds at every `a`.
fn app k x -> r : k~(a -> b), x~a, r~b
    k x

lemma eta k : k~(a -> b)
    ensures app k == k
    proof
        have funext (app k) k

lemma eta_nat u : u~Unit
    ensures app ident == ident
    proof
        have eta ident
