module literal_hidden_types

# Imports that hide the prelude's `String`, `List` and `Char`: the module's
# literals are still the standard library's strings, lists and characters.

import literal_home.names (String, List, Char)

check "ab" == "ab"
check [1, 2] == [1, 2]
check c'a' == c'a'
