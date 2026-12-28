# A name means the same through its module's qualifier as alone.
module named_either_way

import named_either_way.shapes
import named_either_way.shapes (Point, Box, Named)

fn type_or b -> t : b~Bool, t~Type
    if b then Point else Box Int

fn type_or_qualified b -> t : b~Bool, t~Type
    if b then shapes.Point else shapes.Box Int

fn at f a -> n : f~ghost (Type -> Type), a~ghost Type, n~Int
    0

fn arguments -> n : n~Int
    at Box Point

fn arguments_qualified -> n : n~Int
    at shapes.Box shapes.Point

# Where no type is expected it is the constructor.
fn value x -> p : x~Int, p~Point
    let make = Point
    make x

fn value_qualified x -> p : x~Int, p~shapes.Point
    let make = shapes.Point
    make x

instance Named Point
    fn name p
        p.x

instance shapes.Named (shapes.Box a) : shapes.Named a
    fn name b
        shapes.name b.item

class Holder a
    type Part : shapes.Named Part
    fn part x -> p : x~a, p~Part

instance Holder Bool
    type Part = shapes.Point
    fn part b
        shapes.Point 1
