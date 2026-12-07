module blanket_missing_context

# A blanket instance's context is wanted at the type it is used at: `Bag`
# is no `Monad`, so it is no `Applicative`.

import blanket_home.classes (Applicative)

record Bag a
    item~a

fn both x y -> r : x~Bag Int, y~Bag Int, r~Bag Int
    Applicative.map2 (\a b -> a + b) x y

fn generic x y -> r : x~f Int, y~f Int, r~f Int
    Applicative.map2 (\a b -> a + b) x y
