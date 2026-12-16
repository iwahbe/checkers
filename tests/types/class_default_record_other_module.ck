module class_default_record_other_module

# An instance of another module's class takes a default that builds a
# record: `Holder` in its body is the record's constructor, as in the
# class's module, and in its signature the record's type.

import class_home.held (Hold, Holder)

instance Hold Int

fn entry -> e : e~Holder Int
    Hold.hold 5

lemma default_builds_record
    ensures entry == Holder 5
