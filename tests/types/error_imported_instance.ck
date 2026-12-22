module error_imported_instance

# An imported module's instance with an error, given here to a function
# without one: the lemma is set aside.

import error_imported_instance.sized (through)

lemma by_import
    ensures through 1 == 1

lemma no_error
    ensures 1 == 2
