module class_type_default_error_once

import class_type_default_error_once.tagged (Counted, Tagged)

# A class's wrong default for its type is one error, in the class, whether or
# not an instance takes it, and never one at an instance.
class Untaken s
    type Held = Missing
    fn untaken x -> h : x~s, h~Held

class Taken s
    type Held = List
    fn taken x -> h : x~s, h~Held

instance Taken Int
    fn taken x
        x

instance Taken Bool
    fn taken x
        x

# Another module's.
instance Tagged Int
    fn tag x
        x

instance Tagged Bool
    fn tag x
        x

instance Counted Int
    fn few x
        None

# It is for every type the class allows, whatever its instances are for.
record Sorted s : Ord s
    x~s

class Needing s
    type Held = Sorted s
    fn needing x -> h : x~s, h~Held

instance Needing Int
    fn needing x
        Sorted x

class Having s : Ord s
    type Held = Sorted s
    fn having x -> h : x~s, h~Held

instance Having Int
    fn having x
        Sorted x

# Read from the class itself, at the class's parameter.
class Reading s
    type Held = Int
    type Same = Reading.Held s
    fn reading x -> h : x~s, h~Same

instance Reading Int
    fn reading x
        x
