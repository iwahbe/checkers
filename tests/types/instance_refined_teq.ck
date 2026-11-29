module instance_refined_teq

# A type equation in an instance's signature is a precondition: the
# class's signature must imply it, since a call through the class (a
# clause's dictionary) is asked only for the class's equations.

class C a
    fn f x y -> r : x~a, y~b, r~b

instance C Int
    fn f x y -> r : x~Int, y~b, r~b, b == Int
        x

class D a
    fn g x y -> r : x~a, y~b, r~b, b == a

instance D Int
    fn g x y -> r : x~Int, y~b, r~b, Int == b
        x
