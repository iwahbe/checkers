module size_structural

# The structural `size`: an integer's is its absolute value, a value of a
# record more than each of its fields', an array's its length.
export record Pair
    left~Int
    right~List Int

lemma ints n : n~Int
    ensures size n >= 0 and size (-3) == 3 and size 4 == 4

lemma parts p : p~Pair
    ensures size p.left < size p and size p.right < size p

lemma arrays xs : xs~Bytes, len xs > 0
    ensures size xs == len xs

# Written as a measure.
export fn down n -> r : n~Int, r~Nat
    decreasing size n
    if n == 0 then 0 else if n > 0 then 1 + down (n - 1) else 1 + down (n + 1)
