module quoted_home.refined

export fn ok y -> r : y~Int, r~Bool
    y > 0

export fn apply f -> r : f~((y~Int, ok y) -> Int), r~Int
    f 1
