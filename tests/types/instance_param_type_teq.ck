module instance_param_type_teq

# A type equation in an instance's signature may follow from the class's
# parameters' types' equations at the instance, at any depth: a call
# through the class is asked for them too.

record OfInt a : a == Int
    tag~Int

class C t
    fn f p x -> r : p~t b, x~b, r~b

instance C OfInt
    fn f p x -> r : p~OfInt b, x~b, r~b, b == Int
        x

class D t
    fn g ps x -> r : ps~List (t b), x~b, r~b

instance D OfInt
    fn g ps x -> r : ps~List (OfInt b), x~b, r~b, b == Int
        x

class E t
    fn h p x y -> r : p~t b, x~b, y~c, r~c

instance E OfInt
    fn h p x y -> r : p~OfInt b, x~b, y~c, r~c, c == Int
        y
