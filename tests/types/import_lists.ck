# What each form of import brings in: a module its qualifier; a list its
# names, by the names it gives them. A dot reaches a type's constructors
# and a class's functions, whichever name means the type or the class.
module import_lists

import import_lists.shapes
import import_lists.shapes as s
import import_lists.shapes (Shape, Shape as Figure, Circle as Round, Point as P, area as area_of, Named, LIMIT as MOST)
import import_lists.again

lemma listed_by_another_name
    ensures area_of (Round 2) == 12
lemma constructor_through_its_type
    ensures area_of (Shape.Square 2) == 4
lemma constructor_through_its_type_renamed
    ensures area_of (Figure.Square 2) == 4
lemma through_the_module
    ensures shapes.area (shapes.Circle 1) + s.area (s.Shape.Square 1) == 4
lemma record_and_its_constructor_are_one_name
    ensures (P 1).x + (shapes.Point 2).x <= MOST
lemma reexported_by_another_name
    ensures again.surface (again.Shape.Square 3) == 9 and (again.Spot 1).x == 1

fn by_class x -> n : x~Shape, n~Nat
    Named.name x

fn by_class_reexported x -> n : x~again.Shape, n~Nat
    again.Named.name x

fn constructor_as_a_function ns f -> r : ns~Nat, f~(Nat -> a), r~a
    f ns

lemma constructor_through_its_type_is_a_function
    ensures constructor_as_a_function 2 Shape.Circle == Round 2

fn by_type_matched x -> n : x~Shape, n~Nat
    match x
        Circle r -> r
        Square w -> w

fn renamed_type x -> n : x~P, n~Nat
    x.x
