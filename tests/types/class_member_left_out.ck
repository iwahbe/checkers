module class_member_left_out

# A member the class leaves out, whatever its error, is still declared:
# its uses, by either name, report nothing more.

class Pointed f
    fn point x -> r : x~a, r~f a
    fn untyped x -> r : x~f a
    fn shadowed x f -> r : x~f Int, f~Int, r~Int
    fn pinned v f -> r : v~f Int, f~ghost Type, r~Int

record Box a
    item~a

instance Pointed Box
    fn point x
        Box x

fn use_untyped b -> r : b~Box Int, r~Int
    untyped b

fn use_shadowed b -> r : b~Box Int, r~Int
    shadowed b 1

fn use_pinned b -> r : b~Box Int, r~Int
    Pointed.pinned b Box
