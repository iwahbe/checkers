module class_type_error_once.holder

export class Holder s
    type Held
    fn held x -> h : x~s, h~Held
    fn both x -> hs : x~s, hs~List Held
        [held x, held x]
    lemma same x h : x~s, h~Held
        ensures h == h
