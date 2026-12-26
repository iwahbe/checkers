module instance_signature_each_other

# Two instances whose signatures use each other, and two functions of one.
class Bare t
    fn bare n -> r : n~Int, r~t

instance Bare Int
    fn bare n -> r : n~Int, r~Int, r == (if the Bool (bare n) then 1 else 0)
        n

instance Bare Bool
    fn bare n -> r : n~Int, r~Bool, r == (the Int (bare n) == 0)
        n == 0

class Two t
    fn one n -> r : n~Int, r~t
    fn two n -> r : n~Int, r~t

instance Two Int
    fn one n -> r : n~Int, r~Int, r == the Int (two n)
        n
    fn two n -> r : n~Int, r~Int, r == the Int (one n) + 1
        n
