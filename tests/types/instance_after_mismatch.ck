# A missing instance whose type isn't known because of a reported mismatch
# follows from it: one error, not a second about a type the checker made.
module instance_after_mismatch

class Wrap m
    fn wrap x -> r : x~a, r~m a

fn nested x -> r : Wrap m, x~a, r~Bool
    wrap (wrap x)
