module class_default_class_type_param

# A default that recurses with a parameter whose type is the class's type
# (`p~(Elem -> Bool)`): at an instance, `count p rest` is the instance's
# own `count`, on a smaller value.

class Sq s
    type Elem
    fn size xs -> n : xs~s, n~Nat
    fn uncons xs -> r : xs~s, r~Option (Elem, s),
                        match r
                            None           -> size xs == 0
                            Some (_, rest) -> size rest < size xs
    fn count p xs -> r : p~(Elem -> Bool), xs~s, r~Nat
        decreasing size xs
        match uncons xs
            None           -> 0
            Some (x, rest) -> if p x then 1 + count p rest else 0

instance Sq (List a)
    type Elem = a
    fn size xs
        len xs
    fn uncons xs
        match xs
            []        -> None
            x :: rest -> Some (x, rest)

lemma count_positives
    ensures count (\x -> x > 0) [1, 2, -3, 4] == 2
