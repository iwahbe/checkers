module instance_lemma_own_part

# An instance's lemma that uses the class's on parts, as it would its own.
enum Tree
    Leaf
    Node l r : l~Tree, r~Tree

class Size t
    fn count x -> n : x~t, n~Int
    lemma positive x : x~t
        ensures count x > 0

instance Size Tree
    fn count x
        match x
            Leaf     -> 1
            Node l r -> count l + count r
    lemma positive x
        proof
            match x
                Leaf     -> auto
                Node l r ->
                    have Size.positive l
                    have Size.positive r
                    auto
