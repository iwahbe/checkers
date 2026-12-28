# An instance's type named through a qualifier that brings no such name.
module named_either_way_unknown

import named_either_way.shapes

instance shapes.Named shapes.Missing
    fn name x
        0

instance shapes.Named missing.Point
    fn name x
        0
