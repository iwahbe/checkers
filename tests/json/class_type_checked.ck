module class_type_checked

# Each name in a class's types is given once, and nothing not written there.
class Holder s
    type Held = (s, Bool)
    fn held x -> h : x~s, h~Held

instance Holder (List a)
    type Held = Option a
    fn held x
        None
