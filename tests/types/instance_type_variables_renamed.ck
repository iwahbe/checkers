# An instance's type variables and class clauses are the class's under
# names of their own, in any order: `pick` names the class's `b` and `c`
# `p` and `q`, first met in the other order, and `twice` writes the class's
# clauses in the other order. Its postcondition holds at its calls.
module instance_type_variables_renamed

class Pick a
    fn pick w x y -> r : w~a, x~b, y~c, r~b
    fn twice w x y -> r : w~a, x~b, y~c, Ord b, Add c, r~c

instance Pick Int
    fn pick w x y -> r : y~q, w~Int, x~p, r~p, r == x
        x
    fn twice w x y -> r : w~Int, x~p, y~q, Add q, Ord p, r~q
        if le x x then y + y else y

fn picked n -> r : n~Int, r~Int, r == n
    pick 0 n True

lemma pick_gives_second
    ensures pick 1 5 True == 5
lemma twice_adds_third
    ensures twice 1 2 3 == 6
