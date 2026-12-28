module error_debug_instance

# A type's `Debug` instance with an error: a lemma showing a value of the
# type is set aside, and one showing another runs, as do the values a false
# lemma shows.

import std.string (Debug, debug)

record Box
    value~Int

instance Debug Box
    fn debug x
        1

lemma shows_box
    ensures debug [Box 1] == "1"

lemma shows_int
    ensures debug [1] == "1"

lemma compares_boxes
    ensures [Box 1] == [Box 2]
