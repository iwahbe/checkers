module unloaded_importers.by_list

import unloaded_importers (listed, listed_by_another_name as other, Listed, Named, gives)
import std.collection.list

# In a sample:
#
# ```checkers
# #! import unloaded_importers (in_hidden_line)
# lemma one
#     ensures in_hidden_line == in_hidden_line
# ```
#
# Not this module's: `unloaded_importers` isn't its name here.
export fn uses -> n : n~Nat
    listed + other + list.another_modules_name
