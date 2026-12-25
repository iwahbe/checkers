module axiom_class_type

# A class's type is what the instance says it is, refinement and all.
type Pos = n~Int, n > 0

class Box s
    type Item

record Crate

instance Box Crate
    type Item = Pos

fn keep c x -> y : Box s, c~s, x~Box.Item s, y~Box.Item s
    x

fn pass c x -> y : Box s, c~s, x~Box.Item s, y~Box.Item s
    keep c x

# Not at `n = 0`.
lemma wrong c n : c~Crate, n~Int
    ensures (if n > 0 then pass c n else n) == n and n > 0
