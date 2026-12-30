module computed_type.lib

export transparent fn pick b -> r : b~Bool, r~Type
    if b then String else Int

export fn text s -> r : s~String, r~pick True
    s

export fn number n -> r : n~Int, r~pick False
    n
