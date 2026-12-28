module default_at_type_default

# A default whose signature names a class's type with a default is
# checked at it (`Box` is `List s` in `wrap`): an instance giving `Box`
# gives `wrap` too.
class Wrap s
    type Box = List s
    fn wrap x -> r : x~s, r~Box
        [x]

instance Wrap Int

instance Wrap Bool
    type Box = Option Bool

lemma wrap_default_list
    ensures wrap 3 == [3]
