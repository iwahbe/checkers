module clause_lemma.box

export abstract enum Box a +v : Ord a
    Box x : x~v

export fn get b -> x : b~Box a v, x~v
    match b
        Box x -> x

instance Functor (Box a)
    fn fmap g b
        match b
            Box x -> Box (g x)
    lemma fmap_id b
        proof
            match b
                Box _ -> auto
    lemma fmap_comp g h b
        proof
            match b
                Box _ -> auto

export lemma get_fmap g b : Ord a, g~(v -> w), b~Box a v
    ensures get (fmap g b) == g (get b)
    proof
        match b
            Box _ -> auto
