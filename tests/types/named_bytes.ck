# A string given as bytes is quoted as written, though it holds a
# declaration's name.
module named_bytes

fn f -> r : r~String
    "f"

fn f x -> r : x~Int, r~Bytes
    "f"

fn g -> r : r~Bytes
    f
