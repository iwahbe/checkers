module class_default_cycle

# Defaults that call each other: an instance that takes both loops.

class Same s
    fn eq x y -> b : x~s, y~s, b~Bool
        not (ne x y)
    fn ne x y -> b : x~s, y~s, b~Bool
        not (eq x y)

enum One
    One

instance Same One
