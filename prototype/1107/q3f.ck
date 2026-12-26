module q3f
import std.collection.array

fn call f -> r : f~((n~Nat) -> (r~Array Int, forall j : j~Nat, j < len r, r[j] == 0)), r~Array Int
    f 3
