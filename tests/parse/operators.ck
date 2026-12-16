module operators

lemma holds
    ensures (+) 1 2 == 1 + 2
lemma map_holds
    ensures map (+ 1) xs == map (1 +) xs
lemma holds_holds
    ensures f $ g $ h x
lemma holds_2
    ensures (f . g) x == f (g x)
lemma holds_3
    ensures a * b + c * d == (a * b) + (c * d)
lemma zs_holds
    ensures x :: y :: zs == x :: (y :: zs)
lemma holds_4
    ensures a and b or c implies d
lemma holds_5
    ensures -x * y
lemma holds_6
    ensures f -1
lemma holds_7
    ensures not (a < b)

# Glued `.`/`[` vs spaced (#526)
lemma stop_len_src
    ensures v.stop == len src
lemma decimal_scan_json_src
    ensures decimal.scan_json src i
lemma some_src
    ensures Some src[i]
lemma holds_8
    ensures f [i]
lemma value_holds
    ensures (f x).value
lemma holds_9
    ensures b"abc"[0] == 'a'
lemma holds_10
    ensures xs ++ [1, 2] ++ []
lemma holds_11
    ensures (1, "two", c'3')
lemma holds_12
    ensures ()
