# A doc comment's example imports its module, whose error is reported once,
# at its own place:
#
#     lemma one_is_one
#         ensures ONE == 1
module doc_self_error

export let ONE = 1

lemma one_is_two
    ensures ONE == 2
