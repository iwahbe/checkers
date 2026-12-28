# `test` declarations (§17): a function's form, with a result required;
# never exported.
module test_decl

test adds_below a b -> c : a~Int, b~Int, c~Int, a < b, c < a + b
    a + b

test works -> ok : ok~Bool, ok
    True

test no_result : True
    True

export test exported -> ok : ok~Bool, ok
    True
