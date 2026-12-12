module split_abstract

# `split`'s result is abstract: a program takes its pieces off, and neither
# reads nor builds its fields.

fn rest_of xs -> r : xs~Split String, r~String
    xs.rest

fn made s -> r : s~String, r~Split String
    Split (\c -> c == c',') s 1

fn first s -> r : s~String, r~String
    match split (\c -> c == c',') s
        piece :: _ -> piece
        []         -> s
