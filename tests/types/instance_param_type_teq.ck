module instance_param_type_teq

# A type equation in an instance's signature may follow from the class's
# parameters' types' equations, at any depth: a call through the class is
# asked for them too. (The errors on the classes are #899.)

record Same a b : a == b
    tag~Int

class C a
    fn f p x -> r : p~Same a b, x~b, r~b

instance C Int
    fn f p x -> r : p~Same Int b, x~b, r~b, b == Int
        x

class D a
    fn g ps x -> r : ps~List (Same a b), x~b, r~b

instance D Int
    fn g ps x -> r : ps~List (Same Int b), x~b, r~b, b == Int
        x

class E a
    fn h p x y -> r : p~Same a b, x~b, y~c, r~c

instance E Int
    fn h p x y -> r : p~Same Int b, x~b, y~c, r~c, c == Int
        y
