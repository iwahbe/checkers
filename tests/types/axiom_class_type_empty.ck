module axiom_class_type_empty

# A class's type may have no values: what its functions promise doesn't show
# that it has one.
class Box c
    type Item
    fn no i -> r : i~Item, r~Int, r > 3, r < 2

fn outer d i -> r : Box c, d~c, i~Box.Item c, r~Int
    Box.no i

# Not where `p` is `None`.
lemma wrong d p : Box c, d~c, p~Option (Box.Item c)
    ensures match p
        Some i -> outer d i != -7
        None   -> False
