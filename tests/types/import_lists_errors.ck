# What an import doesn't bring in: with a list, the module's name, a type's
# constructors, a class's functions, and a name given another. Each error
# says what to write.
module import_lists_errors

import import_lists_errors.shapes (Shape, Hidden, Drawing, Point as P, Named, area as area_of)
import import_lists_errors.again
import import_lists_errors.named (named)
import import_lists_errors.again (Circle, area)

fn constructor_of_a_listed_type -> r : r~Shape
    Circle 1

fn function_of_a_listed_class x -> r : x~Shape, r~Nat
    name x

fn renamed x -> r : x~Shape, r~Nat
    area x

fn renamed_type x -> r : x~Point, r~Nat
    1

fn module_of_a_list x -> r : x~Shape, r~Nat
    shapes.area x

fn module_of_a_list_constructor -> r : r~Shape
    shapes.Circle 1

fn no_such_constructor -> r : r~Shape
    Shape.Oval 1

fn abstract_type -> r : r~Hidden
    Hidden.One

fn alias_of_a_type -> r : r~Shape
    Drawing.Circle 1

fn reexported_without_its_constructors -> r : r~Shape
    again.Circle 1

fn reexported_by_another_name x -> r : x~Shape, r~Nat
    again.area x

fn module_of_a_list_with_its_name -> n : n~Nat
    named.other
