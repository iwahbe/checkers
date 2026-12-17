module literal_hidden_types

# Imports that hide the prelude's `String`, `List` and `Char`: the module's
# literals are still the standard library's strings, lists and characters.

import literal_home.names (String, List, Char)

lemma string_literal
    ensures "ab" == "ab"
lemma list_literal
    ensures [1, 2] == [1, 2]
lemma char_literal
    ensures c'a' == c'a'
