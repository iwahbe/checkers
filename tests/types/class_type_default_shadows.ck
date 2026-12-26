module class_type_default_shadows

# A name in a class's default is the class's own type, though it is a type
# outside the class too: the error says how to name the other.
import class_type_default_shadows.shapes
import class_type_default_shadows.shapes (Shape as Figure)

record Item
    n~Int

class Own s
    type Item = Item
    type Part = List Item
    fn part x -> r : x~s, r~Part

class Listed s
    type Figure = Figure
    fn listed x -> r : x~s, r~Figure

class Prelude s
    type Option = Option s
    fn prelude x -> r : x~s, r~Option

# The name is the second default's.
class Circle s
    type Whole = List Item
    type Item = Option Whole
    fn circle x -> r : x~s, r~Whole

# With its module, it is the module's.
class Written s
    type Shape = shapes.Shape
    fn written x -> r : x~s, r~Shape

instance Written Int
    fn written x
        shapes.Shape x
