module record_type

# After a record and a dot: nothing, since it is written by its name alone.
import record_type.shapes (Point)

fn build -> r : r~Point
    Point.‸
