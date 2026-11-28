module ctor_expected_index

record Index
    key~Nat

enum At n : n~ghost Nat
    Here

enum Box i : i~ghost Index
    Wrap x : x~At i.key

export fn wrap i x -> r : i~Index, x~At i.key, r~Box i
    Wrap x
