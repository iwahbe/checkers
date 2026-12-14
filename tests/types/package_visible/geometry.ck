module package_visible.geometry

internal fn twice x -> y : x~Int, y~Int, y == x + x
    x + x

internal fn sealed x -> y : x~Int, y~Int
    x + 1

internal transparent fn unsealed x -> y : x~Int, y~Int
    x + 1

internal record Point
    x~Int
    y~Int

internal abstract record Token
    id~Nat

internal fn first -> t : t~Token
    Token 0

fn hidden x -> y : x~Int, y~Int
    x

enum Shape
    Square side : side~Nat

internal class Sized a
    fn size x -> n : x~a, n~Nat

instance Sized Int
    fn size x
        0
