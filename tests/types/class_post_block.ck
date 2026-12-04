module class_post_block

# The class's postcondition is a `match` on several lines, inherited from
# the standard library: shown in full. For a non-empty `w` it returns `w`
# itself, no smaller.
export record Wrap s
    inner~s

instance Seq (Wrap s) : Seq s
    type Elem = Seq.Elem s
    fn size w
        Seq.size w.inner
    fn uncons w
        match w.inner
            []        -> None
            x :: _    -> Some (x, w)
