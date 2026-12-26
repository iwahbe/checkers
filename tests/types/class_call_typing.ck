module class_call_typing

# A call of a class's function in a typing may rely on the declaration's
# conditions, wherever they are written, as any call there may; not on one
# that depends on it.

class Need t
    fn need n -> r : n~Int, n > 0, r~t

instance Need Int
    fn need n
        n

class Make t
    fn make n -> r : n~Int, r~t

instance Make Int
    fn make n
        n

record Box k : k~Int
    v~Int

record Sized k : k~Nat
    v~Int

fn required k b -> r : k~Int, b~Box (need k), k > 0, r~Int
    k

fn alias k b -> r : k~Int, b~Sized (make k), k >= 0, r~Int
    k

fn unmet k b -> r : k~Int, b~Box (need k), k >= 0, r~Int
    k

fn circular k a b -> r : k~Int, a~(x~Int, the Int (need k) > 0), b~(y~Int, the Int (need k) > 0), r~Int
    k

fn circular_alias k a b -> r : k~Int, a~(x~Int, the Nat (make k) >= 0), b~(y~Int, the Nat (make k) >= 0), r~Int
    k
