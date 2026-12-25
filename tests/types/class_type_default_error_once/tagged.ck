module class_type_default_error_once.tagged

export class Tagged s
    type Tag = List
    fn tag x -> r : x~s, r~Tag

export record Few n : n~Int, n > 0
    x~Int

export class Counted s
    type Count = Few 0
    fn few x -> r : x~s, r~Option Count
