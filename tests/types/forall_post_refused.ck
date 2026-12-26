# Where a `forall` can't be, and a postcondition's that no caller could use.
module forall_post_refused

type Zeros = xs~Array Int, forall i : i~Nat, i < len xs, xs[i] == 0

fn inside xs -> r : xs~List (ys~Array Int, forall i : i~Nat, i < len ys, ys[i] == 0), r~Nat
    len xs

fn taken f -> r : f~(x~Int -> y~Int, forall z : z~Int, y >= z), r~Int
    f 0

record Held
    cells~Array Int, forall i : i~Nat, i < len cells, cells[i] == 0

fn unnamed x -> r : x~Array Int, forall i : i~Nat, i < len x, x[i] == 0, r~Bool
    True

fn computed xs -> r : xs~Array Int, r~Bool
    forall i : i~Nat, i < len xs, xs[i] == 0

fn negative n -> r : n~Nat, r~Array U8, (forall i : i~Nat, i < len r, r[i] == 0) implies n == 1
    b""

# Nothing reads `r` at `j`.
fn bound n -> r : n~Nat, r~Nat, forall j : j~Nat, j < n, r > j
    n

# `r[j + 1]` isn't a read at `j`.
fn after n -> r : n~Nat, r~Array U8, forall j : j~Nat, j + 1 < len r, r[j + 1] == 0
    b""

# Nor is there one at `k`.
fn one_of_two n -> r : n~Nat, r~Array U8, forall j k : j~Nat, k~Nat, j < len r, k > 0, r[j] < k
    b""

test ran n -> r : n~Nat, r~Array U8, forall j : j~Nat, j < len r, r[j] == 0
    b""
