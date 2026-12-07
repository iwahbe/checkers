module blanket_lemma_constructor

# A blanket instance of a class over type constructors: its lemmas are
# proved once, from its context's lemmas, and used at a type parameter.

class Chain m
    fn wrap x -> r : x~a, r~m a
    fn chain mx k -> r : mx~m a, k~(a -> m b), r~m b
    lemma left_id x k : x~a, k~(a -> m b)
        ensures chain (wrap x) k == k x
    lemma right_id mx : mx~m a
        ensures chain mx (\x -> wrap x) == mx

class Zip f
    fn map2 g fa fb -> r : g~(a -> b -> c), fa~f a, fb~f b, r~f c
    fn wrapped x -> r : x~a, r~f a
    lemma same g fa fb : g~(a -> b -> c), fa~f a, fb~f b
        ensures map2 g fa fb == map2 g fa fb
    lemma left x fb : x~a, fb~f b
        ensures map2 (\p q -> q) (Zip.wrapped x) fb == fb

instance Zip m : Chain m
    fn map2 g ma mb
        chain ma (\a -> chain mb (\b -> wrap (g a b)))
    fn wrapped x
        wrap x
    lemma left x fb
        proof
            have Chain.left_id x (\a -> chain fb (\b -> wrap b))
            have Chain.right_id fb

fn second x fb -> r : Chain m, x~a, fb~m b, r~m b, r == fb
    have Zip.left x fb
    map2 (\p q -> q) (Zip.wrapped x) fb
