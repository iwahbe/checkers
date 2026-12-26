# A smaller size isn't a smaller `len`: where a call makes only the size
# smaller, the error says to measure by it.
module size_not_len

import size_not_len.sealed (list_rest, array_rest)

fn by_list xs -> n : xs~List a, n~Nat
    decreasing len xs    # error E0450
    if len xs == 0 then 0 else 1 + by_list (list_rest xs)

fn by_array xs -> n : xs~Array a, n~Nat
    decreasing len xs    # error E0450
    if len xs == 0 then 0 else 1 + by_array (array_rest xs)

fn by_size xs -> n : xs~Array a, n~Nat
    decreasing size xs
    if len xs == 0 then 0 else 1 + by_size (array_rest xs)

# Neither gets smaller: no such help.
fn by_neither xs -> n : xs~List a, n~Nat
    decreasing len xs    # error E0450
    if len xs == 0 then 0 else 1 + by_neither xs
