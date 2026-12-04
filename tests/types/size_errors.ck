module size_errors

# A size only compares, with a size of a value of the same type.

fn more xs -> r : xs~List Int, r~Bool
    size xs + size xs > size xs                 # error E0210

fn mixed xs n -> r : xs~List Int, n~Nat, r~Bool
    size xs < size n                            # error E0201

fn number xs -> r : xs~List Int, r~Nat
    size xs                                     # error E0201

# Counted by its type: one known only when the program runs has no
# descriptor to pass.
fn measured x -> r : x~a, r~Bool
    size x < size x

fn direct b x -> r : b~Bool, x~(if b then U8 else Int), r~Bool
    size x == size x                            # error E0293

fn through b x -> r : b~Bool, x~(if b then U8 else Int), r~Bool
    measured x                                  # error E0293
