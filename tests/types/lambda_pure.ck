module lambda_pure

# A class's function called in a lambda's body, where a later use of the
# lambda's result decides the instance.

fn by_line u -> r : u~Unit, r~Option Unit
    do
        k <- pure (\a -> pure ())
        k 1
