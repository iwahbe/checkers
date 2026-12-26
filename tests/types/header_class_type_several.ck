# Each clause in a class's header is at the parameters it names.
module header_class_type_several

class Has s
    type Elem

class Two s t : Has s, Has t
    fn conv x k -> r : x~Has.Elem s, k~s, r~Has.Elem t
    fn other x k l -> r : Has u, Has.Elem u == Has.Elem s, x~u, k~s, l~t, r~t

instance Has (List a)
    type Elem = a

instance Has Int
    type Elem = Bool

instance Has String
    type Elem = Char

instance Two Int String
    fn conv x k
        if x then 'y' else 'n'
    fn other x k l
        l

fn generic x k l -> r : Two s t, x~Has.Elem s, k~s, l~t, r~Has.Elem t
    conv x k

fn known l -> r : l~String, r~Char
    generic True 1 l
