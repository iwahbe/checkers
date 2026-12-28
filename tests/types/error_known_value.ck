module error_known_value

# A value that needs a type with an error isn't computed when compiling.

record Box
    value~List

fn open b -> r : b~Box, r~String
    b.value

let TEXT = open (Box 5)

fn below x -> r : x~Int, r~Int, x < len TEXT, r <= len TEXT
    x + 1
