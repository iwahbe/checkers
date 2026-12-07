module blanket_orphan

# A blanket instance is only in its class's package: `Ord` is the standard
# library's.

class Rank a
    fn rank x -> n : x~a, n~Int

instance Add a : Rank a
    fn add x y
        x
