module closed_lemma_have

import std.string (fold_case)

# A closed lemma is a lemma like any other: decided by running it, it is
# then a fact `have` brings in. The prover knows only `fold_case`'s type,
# so without the `have` the postcondition can't be proved.

lemma folds_sharp_s
    ensures fold_case "Straße" == "strasse"

fn folded -> r : r~String, r == "strasse"
    have folds_sharp_s
    fold_case "Straße"

lemma folded_twice s : s~String, s == "Straße"
    ensures fold_case s ++ fold_case s == "strassestrasse"
    proof
        have folds_sharp_s
        auto

fn unfolded -> r : r~String, r == "strasse"
    fold_case "Straße"

# A false closed lemma is reported where it is declared, whatever `have`s
# it.
lemma folds_to_capitals
    ensures fold_case "Straße" == "STRASSE"

fn capitals -> r : r~String, r == "STRASSE"
    have folds_to_capitals
    fold_case "Straße"
