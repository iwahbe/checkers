module blanket_overlap_elsewhere

# An instance of a class with a blanket instance in another module
# overlaps it.

import blanket_home.classes (Applicative)

record Pair a
    x~a
    y~a

instance Applicative Pair
    fn map2 g fa fb
        Pair (g fa.x fb.x) (g fa.y fb.y)
