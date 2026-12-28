module main

import lib.internal_only
import lib.private_only (hidden)
import lib.hidden
import lib.picks
import lib.uses

lemma shared_is_one
    ensures internal_only.shared == uses.one
