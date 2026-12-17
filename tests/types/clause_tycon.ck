module clause_tycon

# A type applied to the parameters its header's clauses mention is a type
# constructor of the rest, its dictionaries found there: `Box a` is one of
# one parameter, as `Result e` is.

enum Box a v : Ord a
    Box key val : key~a, val~v

instance Functor (Box a)
    fn fmap g b
        match b
            Box k x -> Box k (g x)
    lemma fmap_id b
        proof
            auto
    lemma fmap_comp g h b
        proof
            auto

fn doubled xs -> r : Functor f, xs~f Int, r~f Int
    fmap (\n -> n * 2) xs

fn by_class b -> r : b~Box a Int, r~Box a Int
    doubled b

fn by_fmap b -> r : b~Box a Int, r~Box a Int
    fmap (\n -> n + 1) b

lemma by_class_doubles_box
    ensures by_class (Box "k" 21) == Box "k" 42
