# An instance can't give a resource's type for a class's type: a function
# for any instance couldn't tell.
module class_type_resource

import std.files (File)

class Opens t
    type Handle
    fn handle x -> h : x~t, h~Handle

fn drops x -> r : Opens t, x~t, r~Unit
    let h = Opens.handle x
    ()

# Fine: a resource's only for a `List File`.
instance Opens (List a)
    type Handle = Option a
    fn handle xs
        None

# Errors.
instance Opens Bool
    type Handle = Option File
    fn handle x
        None

instance Opens Int
    type Handle = own (Unit -> Unit)
    fn handle x
        \u -> ()

class Default t
    type Kept = File

instance Default Int
