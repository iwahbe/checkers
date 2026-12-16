# `internal` declarations are seen by the package's other modules as exports
# are: imported by name or used qualified (a class's functions too), sealed
# unless `transparent`; an `internal abstract` type's constructors stay
# private. A private name gets a help to mark it `internal`.
module package_visible

import package_visible.geometry (twice, Point, Token, first, Sized)
import package_visible.geometry as g

lemma twice_holds
    ensures twice 2 == 4
lemma twice_2
    ensures g.twice 3 == 6

fn origin -> p : p~Point
    Point 0 0

lemma seen_through x : x~Int
    ensures g.unsealed x == x + 1

lemma sealed_here x : x~Int
    ensures g.sealed x == x + 1

fn measure x -> n : Sized a, x~a, n~Nat
    Sized.size x

lemma sized_size_twice
    ensures g.Sized.size (twice 1) == 0

fn forged -> t : t~Token
    Token 1

lemma hidden_holds
    ensures g.hidden 1 == 1
lemma square
    ensures g.Square 2 == g.Square 2
