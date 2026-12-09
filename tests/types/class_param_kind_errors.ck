module class_param_kind_errors

# A class's parameter taken explicitly at another kind than its own: a
# `Type` as `ghost (Type -> Type)` in the class, a type constructor as
# `ghost Type` in an instance's own signature.

class Sized t
    fn size x -> n : x~t, n~Int
    fn named t -> n : t~ghost (Type -> Type), n~Int

class Pointed f
    fn point x -> r : x~a, r~f a
    fn arity f -> n : f~ghost (Type -> Type), n~Int

instance Pointed Option
    fn point x -> r : x~a, r~Option a
        Some x
    fn arity f -> n : f~ghost Type, n~Int
        1
