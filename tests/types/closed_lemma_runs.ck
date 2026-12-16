module closed_lemma_runs

import std.string (debug, fold_case)

# A lemma with no parameters is decided by running it, never by the prover:
# `walk` would have to be unfolded ten thousand times, and `fold_case` and
# `debug` are built in, so the prover knows only their types.

fn walk n acc -> r : n~Nat, acc~Nat, r~Nat
    decreasing n
    if n == 0 then acc else walk (n - 1) (acc + 1)

lemma walks_back
    ensures walk 10000 0 == 10000

lemma folds_case
    ensures fold_case "Straße" == "strasse"

lemma shows_a_list
    let xs = [1, 2]
    ensures debug xs == "[1, 2]"
