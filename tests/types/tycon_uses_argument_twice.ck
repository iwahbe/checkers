# A type constructor that uses its argument twice is no type's short of a
# parameter, so it has no instance; one that uses it only last has the type's.
module tycon_uses_argument_twice

class Hold f
    fn held x -> n : x~f a, n~Int

record Two a b
    one~a
    two~b

instance Hold (Two a)
    fn held x
        1

fn use f x -> r : f~ghost (Type -> Type), Hold f, x~f Int, r~Int
    held x

fn at_both x : x~Two Int Int
    use (\y -> Two y y) x

fn at_last x : x~Two Bool Int
    use (\y -> Two Bool y) x
