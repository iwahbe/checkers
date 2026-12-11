# An exported class's functions' signatures and lemmas' statements name
# only exported declarations (E0374).
module exposed_class

enum Unit
    One

fn trivial x -> r : x~Int, r~Bool
    True

export class Make a
    fn make u -> r : u~Unit, r~a
    lemma made x y : x~Int, y~a
        ensures trivial x
