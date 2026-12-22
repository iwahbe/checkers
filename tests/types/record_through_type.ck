# A record and its constructor are one name: nothing is reached through its
# type. An enum's constructor is, one of the enum's own name too.
module record_through_type

import record_through_type.shapes
import record_through_type.shapes (Point, Size as S, Rose as R)

type Place = p~Point

fn by_its_name -> p : p~Point
    Point.Point 1

fn renamed_by_the_declared -> s : s~S
    S.Size 1

fn renamed_by_the_new -> s : s~S
    S.S 1

fn through_the_module -> s : s~shapes.Point
    shapes.Point.Point 1

fn through_an_alias -> p : p~Point
    Place.Point 1

fn no_such_name -> p : p~Point
    Point.Other 1

fn written_alone -> n : n~Nat
    (Point 1).x + (S 1).w + (shapes.Size 1).w

fn an_enum_of_the_same_name -> r : r~R
    R.Rose 1

fn an_enum_through_the_module -> r : r~R
    shapes.Rose.Rose 1
