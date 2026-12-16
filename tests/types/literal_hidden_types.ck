module literal_hidden_types

# Imports that hide the prelude's `String`, `List` and `Char`: the module's
# literals are still the standard library's strings, lists and characters.

import literal_home.names (String, List, Char)

lemma holds
    ensures "ab" == "ab"
lemma holds_holds
    ensures [1, 2] == [1, 2]
lemma holds_2
    ensures c'a' == c'a'
