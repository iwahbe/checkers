module kind_marks

# A mark is glued to the argument it is about.
enum Free f a : f~( + Type->Type ), a~Type
    Done x : x~a

record Two f g h : f~(+Type  ->  -Type->  + Type->Type), g~(+ (Type->Type) -> Type), h~(-  Type -> Type)
    at~List (+m.T->Type)

# A section is not.
fn sections n -> r : n~Int, r~List Int
    [(+n) 1, (+ n) 1, (+1) n, (+ f (\x->x)) n, 1 +n]
