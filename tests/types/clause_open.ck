module clause_open

import clause_open.defs (Shared)

# A header clause about a parameter the instance's head leaves open can't
# be found where the type is applied: `fmap` chooses that parameter.

enum Box a v : Ord v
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

instance Functor (Shared a)
    fn fmap g b
        b
    lemma fmap_id b
        proof
            auto
    lemma fmap_comp g h b
        proof
            auto
