module blanket_known

# A blanket instance used at a known type: `Applicative Box` is the
# instance for every `Monad`, with `Box`'s.

import blanket_home.classes (Applicative, Box)

fn both x y -> r : x~Box Int, y~Box Int, r~Box Int
    Applicative.map2 (\a b -> a + b) x y

check (both (Box 1) (Box 2)).item == 3
