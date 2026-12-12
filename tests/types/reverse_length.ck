# `list.reverse` promises its length: no lemma needed.
module reverse_length

import std.collection.list

fn last_two xs -> r : xs~List Int, len xs >= 2, r~List Int
    take 2 (list.reverse xs)
