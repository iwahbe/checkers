# A class used at a refinement alias inside a promise's `forall` is checked
# for every value the `forall` ranges over.
module forall_post_class_alias

class Make t
    fn make n -> r : n~Int, r~t

instance Make Int
    fn make n
        n

fn natural x -> r : x~Nat, r~Bool, r
    x >= 0

fn wrong n -> f : n~Int, f~(Int -> Bool), forall x : x~Int, f x == natural (the Nat (make x))
    \x -> True

fn right n -> f : n~Int, f~(Int -> Bool), forall x : x~Int, x >= 0, f x == natural (the Nat (make x))
    \x -> True
