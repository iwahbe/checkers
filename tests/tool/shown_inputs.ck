module shown_inputs

# A failing test shows an input whose field's type a function gives, or a
# type constructor parameter applied, as that type says.

fn pick b -> r : b~Bool, r~Type
    if b then String else Int

record Picked
    b~Bool
    x~pick b
    xs~List (pick b)

record Wrap a
    a~a

record At f : f~(Type -> Type)
    x~f String
    n~Int

test picked p -> ok : p~Picked, ok~Bool, ok
    not p.b

test applied a -> ok : a~At Wrap, ok~Bool, ok
    a.n < 3
