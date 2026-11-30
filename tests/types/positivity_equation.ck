module positivity_equation

# A field that is a type, which an equation says is the type declared.
enum Bad
    MkBad t f : t~Type, f~(t -> Int), t == Bad

# Through a type's argument: `List t == List Bad` says `t == Bad`.
enum Hidden
    MkHidden t f : t~Type, f~(t -> Int), List t == List Hidden

# Through a parameter: `Box a` uses `a` to the left of an `->`, so `Box`
# may not hold `Loop`.
enum Box a
    MkBox t f : t~Type, f~(t -> Int), t == a

enum Loop
    MkLoop b : b~Box Loop

# An equation that puts the type declared only where a value of it is held
# is fine.
enum Good
    Leaf
    Node t x : t~Type, x~t, t == Good
