module constant_itself

# A constant whose value needs itself through the functions it uses: by their
# bodies, by a signature, and by a function that is its value.
let BODY = body 0

fn body n -> r : n~Int, r~Int
    next n

fn next n -> r : n~Int, r~Int
    BODY + 1

let SIGNATURE = by_signature 0

fn by_signature n -> r : n~Int, r~Int, signature n == signature n
    n

fn signature n -> r : n~Int, r~Int
    SIGNATURE + n

let VALUE = by_value

fn by_value n -> r : n~Int, r~Int, value n == value n
    n

fn value n -> r : n~Int, r~Int
    VALUE n
