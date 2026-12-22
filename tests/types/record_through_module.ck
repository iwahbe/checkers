# Only the module's name is brought in: the record is written through it.
module record_through_module

import record_through_module.shapes

fn through_its_type -> p : p~shapes.Point
    shapes.Point.Point 1
