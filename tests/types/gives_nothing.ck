module gives_nothing

# Its declarations are all private: importing it is an error.
import gives_nothing.private_only
# Its `internal` declarations are seen within the package.
import gives_nothing.internal_only (Pick)
# Its instance is what it gives.
import gives_nothing.instance_only

check internal_only.shared == 1
check private_only.hidden == 1
check the Int Pick.pick == 3
