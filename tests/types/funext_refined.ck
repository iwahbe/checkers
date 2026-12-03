# Two functions are equal when they agree at every value of their
# parameter's type: `funext` and `bind_ext` hold at a refined type too.
module funext_refined

fn ident x -> r : x~Nat, r~Int
    x

fn clamp x -> r : x~Nat, r~Int
    if x > 0 then x else 0

lemma same_on_nat u : u~Unit
    ensures forall x : x~Nat, ident x == clamp x

lemma by_funext u : u~Unit
    ensures ident == clamp
    proof
        have same_on_nat ()
        have funext ident clamp

# They agree at every `Nat`, so this is false.
lemma differ u : u~Unit
    ensures ident != clamp

lemma by_funext_false u : u~Unit
    ensures False
    proof
        have same_on_nat ()
        have funext ident clamp

lemma wrapped k1 k2 : k1~(a -> b), k2~(a -> b), same: forall x : x~a, k1 x == k2 x
    ensures Some k1 == Some k2
    proof
        have funext k1 k2

lemma by_wrapped u : u~Unit
    ensures Some ident == Some clamp
    proof
        have same_on_nat ()
        have wrapped ident clamp

lemma by_bind_ext mx : mx~Option Nat
    ensures bind mx (\x -> Some (ident x)) == bind mx (\x -> Some (clamp x))
    proof
        have same_on_nat ()
        have bind_ext mx (\x -> Some (ident x)) (\x -> Some (clamp x))

lemma by_option k1 k2 : k1~(Option Nat -> Int), k2~(Option Nat -> Int), same: forall x : x~Option Nat, k1 x == k2 x
    ensures k1 == k2
    proof
        have funext k1 k2

# A lambda is a function of its parameter's type: one equal to `ident`
# where it is given.
lemma lambda_at_nat u : u~Unit
    ensures ident == (\x -> if x >= 0 then x else 7)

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
