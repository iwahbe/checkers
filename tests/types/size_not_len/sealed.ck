module size_not_len.sealed

export fn list_rest xs -> r : xs~List a, len xs > 0, r~List a, size r < size xs
    match xs
        _ :: rest -> rest

export fn array_rest xs -> r : xs~Array a, len xs > 0, r~Array a, size r < size xs
    match xs
        _ :: rest -> rest
