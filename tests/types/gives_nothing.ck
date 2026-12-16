module gives_nothing

# Its declarations are all private: importing it is an error.
import gives_nothing.private_only
# Its `internal` declarations are seen within the package.
import gives_nothing.internal_only (Pick)
# Its instance is what it gives.
import gives_nothing.instance_only
# Its instance is of a type no other module can name: it gives nothing.
import gives_nothing.private_instance

lemma internal_only_shared
    ensures internal_only.shared == 1
lemma private_only_hidden
    ensures private_only.hidden == 1
lemma the_int_pick
    ensures the Int Pick.pick == 3
