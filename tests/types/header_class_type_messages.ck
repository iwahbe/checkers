# At an instance, a header's class's type is the type its instance gives.
module header_class_type_messages

class Has s
    type Elem

class Make s : Has s
    fn make x -> r : x~Has.Elem s, r~s

class Low s : Make s
    fn low x -> r : x~Has.Elem s, r~List (Has.Elem s)

instance Has (List a)
    type Elem = a

instance Make (List a)
    fn make x
        x

instance Low (List a)
    fn low x
        x

fn known -> r : r~List Int
    make "a"

fn generic x -> r : Low s, x~s, r~s
    make x
