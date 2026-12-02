module class_own_at_instance

# A class's `own` on a type its parameter decides is the class's: at an
# instance's type it is neither implied (a resource) nor useless (none).

class Wrap m
    fn unwrap mx -> r : mx~own m a, r~a

record Once a
    step~own (Unit -> a)

instance Wrap Once
    fn unwrap mx
        mx.step ()

class Count m
    fn count mx -> r : mx~own m Int, r~Int

instance Count Option
    fn count mx
        match mx
            Some n -> n
            None   -> 0

# An instance's own signature is its own: an `own` there is judged.
instance Count List
    fn count xs -> r : xs~own List Int, r~Int
        len xs
