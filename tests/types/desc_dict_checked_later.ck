module desc_dict_checked_later

# An instance's function that builds another instance's dictionary, checked
# before that instance's functions, is given the descriptors the dictionary
# keeps: `each` builds `Chain (Act e)`'s, which keeps `e`'s (its `chain`
# shows values of `Act e b`), so the prover knows what `each` gives.

import std.string (debug)

class Give f
    fn give x -> r : x~a, r~f a
    fn each g xs -> r : g~(a -> f b), xs~List a, r~f (List b)
    lemma each_nil g xs : g~(a -> f b), xs~List a, xs == []
        ensures each g xs == give []

class Chain m : Give m
    fn chain ma k -> r : ma~m a, k~(a -> m b), r~m b

record Act e a
    run~Result e a

instance Give (Act e)
    fn give x
        Act (Ok x)
    fn each g xs
        walk g xs
    lemma each_nil g xs

instance Chain (Act e)
    fn chain ma k
        match ma.run
            Ok x  -> k x
            Err y -> shown (Act (Err y))

fn walk g xs -> r : Chain m, g~(a -> m b), xs~List a, r~m (List b)
    match xs
        []        -> give []
        x :: rest -> chain (g x) (\y -> walk g rest)

# `x`, once it is shown.
fn shown x -> r : x~a, r~a
    if debug x == "" then x else x
