module partial_across.loop

export partial fn down n -> r : n~Int, r~Int
    if n <= 0 then 0 else down (n - 1)
