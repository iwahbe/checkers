module class_type_domain

# A function given to `list.map` over `list.from s` is called with the
# string's characters: `Seq.Elem String` is `Char`, its refinement too.

import std.collection.list
import std.string

fn shown s -> r : s~String, r~List String
    list.map string.from_char (list.from s)
