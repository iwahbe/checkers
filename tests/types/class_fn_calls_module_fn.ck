module class_fn_calls_module_fn

record Sized n : n~Int
    tag~Int

fn twice n -> r : n~Int, r~Int
    2 * n

class D a
    fn k n x -> r : n~Int, x~a, r~Sized (twice n)

instance D Int
    fn k n x
        Sized x

fn by_class x -> r : x~Int, r~Sized 6
    k 3 x

fn wrong_size x -> r : x~Int, r~Sized 3
    k 3 x
