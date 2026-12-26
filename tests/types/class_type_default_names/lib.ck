module class_type_default_names.lib

export record Count
    n~Int

export class Far s
    type Item = Unit
    type Part = List Item : p~Part, True
    type Unit = Count
    fn far x -> r : x~s, r~Part
