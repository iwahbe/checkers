# A module's doc comment blocks import it (#650): what it exports, by name,
# with no import line:
#
#     lemma double_exported
#         ensures double 2 == 4
#     lemma two_exported
#         ensures TWO == 2
#
# A block that imports it itself is left as it is:
#
#     import doc_import (double)
#     lemma double_imported_itself
#         ensures double 1 == 2
#
# A name it doesn't export isn't brought in, so this is reported:
#
#     lemma halve_not_exported
#         ensures halve 4 == 2
module doc_import

export fn double n -> m : n~Nat, m~Nat
    n + n

export let TWO = 2

fn halve n -> m : n~Nat, m~Nat
    n / 2

lemma halve_halves
    ensures halve 4 == 2
