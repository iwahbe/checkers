module blanket_param

# A blanket instance used at a type parameter with only its context's
# clause: `Monad m` gives `Applicative m`.

import blanket_home.classes (Monad, Applicative, Box)

fn pair x y -> r : Monad m, x~m a, y~m b, r~m (a, b)
    Applicative.map2 (\a b -> (a, b)) x y

check (pair (Box 1) (Box True)).item == (1, True)
