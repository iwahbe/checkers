module instance_signature_descends

# A function whose signature uses the instance's function, which calls it on
# parts; and a signature giving the instance to a function that uses another
# of its functions only.
export enum Tree
    Leaf
    Node l r : l~Tree, r~Tree

export class Size t
    fn count x -> n : x~t, n~Int
    fn twice x -> n : x~t, n~Int

export transparent fn counted x -> n : Size t, x~t, n~Int
    count x

fn weigh x -> n : x~Tree, n~Int, n == Size.count x
    match x
        Leaf     -> 1
        Node l r -> weigh l + weigh r

instance Size Tree
    fn count x
        match x
            Leaf     -> 1
            Node l r -> weigh l + weigh r
    fn twice x -> n : x~Tree, n~Int, n == counted x + counted x
        count x + count x
