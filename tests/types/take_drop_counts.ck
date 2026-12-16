# `take` and `drop` take a count up to the length, `len xs` and 0 on an
# empty sequence included, and none past it: nothing clamps.
module take_drop_counts

import std.collection.array

fn none xs -> r : xs~List Int, r~List Int
    take 0 xs

fn every xs -> r : xs~List Int, r~List Int
    take (len xs) xs

fn of_empty -> r : r~Array Int
    drop 0 (array.from [])

fn past_end xs -> r : xs~Array Int, r~Array Int
    take (len xs + 1) xs
