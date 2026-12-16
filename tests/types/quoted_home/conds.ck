module quoted_home.conds

export fn ok y -> r : y~Int, r~Bool
    y > 0

export fn need y -> r : y~Int, ok y, r~Int
    y

export record Box
    v~Int, ok v

export type Okay = y~Int, ok y
