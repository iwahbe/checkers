module error_imported_instance.sized

export class Sized s
    fn size x -> n : x~s, n~Int

instance Sized Int
    fn size x
        "text"

export fn through x -> r : Sized s, x~s, r~Int
    size x
