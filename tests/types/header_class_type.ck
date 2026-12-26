# A class's functions, conditions, defaults, lemmas and own types name the
# types of the classes in its header, and of those these hold.
module header_class_type

class Has s
    type Elem

class Mid s : Has s
    fn mid x -> r : x~s, r~s

class Low s : Mid s
    type Row = List (Has.Elem s)
    type Own : o~List (Has.Elem s), o != []
    fn low x -> r : x~Has.Elem s, r~s
    fn row x -> r : x~s, r~Row
    fn own_of x -> r : x~Has.Elem s, r~Own
    fn cond x xs -> r : x~Has.Elem s, xs~List (Has.Elem s), xs == [x], r~s, low x == r
    fn pair x -> r : x~Has.Elem s, r~(Has.Elem s, s)
        (x, low x)
    lemma low_law x : x~Has.Elem s
        ensures mid (low x) == low x

instance Has (List a)
    type Elem = a

instance Mid (List a)
    fn mid x
        x

instance Low (List a)
    type Own = (o~List a, o != [])
    fn low x
        [x]
    fn row x
        x
    fn own_of x
        [x]
    fn cond x xs
        xs

fn generic x -> r : Low s, x~Has.Elem s, r~s, mid r == r
    have Low.low_law x
    low x

fn known x -> r : x~Int, r~(Int, List Int)
    pair x
