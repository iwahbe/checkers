module main

import lib.internal_only
import lib.private_only (hidden)
import lib.hidden
import lib.picks
import lib.uses

check internal_only.shared == uses.one
