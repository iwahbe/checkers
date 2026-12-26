module q3
import std.collection.array

class Move c
    fn move x xs -> r : x~c, xs~Array Int, r~Array Int, len r == len xs, forall j : j~Nat, j < len xs, r[j] == xs[j] + 1

enum Id
    Id

# doesn't meet its class's promise
instance Move Id
    fn move x xs -> r
        xs

# a caller through the class
fn second y xs -> r : Move c, y~c, xs~Array Int, 1 < len xs, r~Int, r == xs[1] + 1
    (move y xs)[1]
