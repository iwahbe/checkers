module class_type_default_names_errors.lib

export record Keys a : Ord a
    keys~List a

export class Far s
    type Item = Int
    type Part = Keys Item
    fn far x -> r : x~s, r~List Part
