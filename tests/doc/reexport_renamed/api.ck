# The interface.
#
# The [surface] of a [Shape], [Round] ones or others.
#
# ```checkers
# import api (surface, Shape, Round)
#
# fn two -> n : n~Nat
#     surface (Round 1) + surface (Shape.Square 1)
# ```
module api

export import shape (Shape, Circle as Round, area as surface, Point as Spot)

# The square of width 1, in a [Spot]'s place.
export fn unit p -> s : p~Spot, s~Shape, surface s == surface (Shape.Square 1)
    Shape.Square 1

# Two of them.
#
# ```checkers
# lemma units
#     ensures unit (Spot 1) == unit (Spot 1)
# ```
export let UNITS = [Round 1, Shape.Square 1]
