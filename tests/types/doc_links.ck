# doc_links.ck — doc comments' links and code (#642 e): [twice], [`Pt`],
# [Pt.x], [`std.collection.list`], [Option] and [Some] resolve; [nothing] and
# [list.nope] don't (W030); [helper] isn't exported (W031); [x, y], [0] and
# `[code]` aren't links, nor is [a link](https://example.com), and [defined]
# has a definition.
#
# [defined]: https://example.com
#
# ```
# #! import doc_links
# lemma twice_doubles
#     ensures doc_links.twice 2 == 4
# ```
module doc_links

import std.collection.list

# A point, with [len] in scope.
export record Pt
    x~Nat
    y~Nat

# Twice `n`.
#
# ```checkers,compile_fail,E0201
# #! import doc_links
# lemma twice_of_string
#     ensures doc_links.twice "a" == 1
# ```
#
# ```checkers,compile_fail
# lemma one_plus_one
#     ensures 1 + 1 == 2
# ```
#
# ```checkers,compile_fail,E0201
# lemma nat_below_zero
#     ensures 1 - 2 == 0
# ```
#
# ```
# lemma thrice_triples
#     ensures thrice 1 == 3
# ```
#
# ```checkers,ignore
# fn not checked
# ```
#
# ```sh
# not checkers
# ```
export fn twice n -> r : n~Nat, r~Nat
    helper n + helper n

fn helper n -> r : n~Nat, r~Nat
    n
