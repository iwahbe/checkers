# `export import` re-exports (§6 rule 12): importers of `shapes` get what it
# re-exports, from two modules, by name and through its qualifier; a type,
# and its constructors through it, a class with its instances, an `internal`
# declaration of the package; sealed or `transparent` as declared. The same
# declaration imported from two modules, or through a module re-exporting
# a re-export, is one declaration: no clash. Without a list, a re-export
# passes on everything the module exports.
module reexport

import reexport.shapes (Circle, area, twice, Square, side, Shape)
import reexport.shapes
import reexport.circle
import reexport.circle (area)
import reexport.all (Circle)
import reexport.everything

lemma area_by_name
    ensures area (Circle 2) == 12
lemma area_by_qualifier
    ensures shapes.area (shapes.Circle 1) == 3
lemma twice_same_declaration
    ensures twice 2 == shapes.twice 2
lemma side_constructors
    ensures side Square.Unit + side (shapes.Square.Side 4) == 5
lemma class_instance_reexported
    ensures Shape.sides (Circle 1) == 0
lemma reexport_of_reexport
    ensures everything.side (everything.Side 2) == (everything.Corner 2).at

lemma sealed_post c : c~Circle
    ensures area c == 3 * c.r * c.r

lemma transparent_body n : n~Nat
    ensures shapes.side (Square.Side n) == n

lemma one_declaration c : c~Circle
    ensures area c == circle.area c

fn wrong -> n : n~Nat
    shapes.Circle 1

# Named through the module that re-exports it here.
fn wrong_corner -> n : n~Nat
    shapes.Corner 1
