module exposed_internal.shapes

internal record Size
    n~Int

internal fn measure x -> r : x~Int, r~Int
    x

record Hidden
    n~Int

internal fn by_private h -> r : h~Hidden, r~Int
    h.n
