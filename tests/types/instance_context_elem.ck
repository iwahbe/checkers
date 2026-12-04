module instance_context_elem

# An instance whose type is its context's (`Elem = Seq.Elem s`): its
# functions, and the class's lemma about them, are proved through the
# context's dictionary.
export record Wrap s
    inner~s

instance Seq (Wrap s) : Seq s
    type Elem = Seq.Elem s
    fn uncons w
        match w.inner
            []        -> None
            x :: rest -> Some (x, Wrap rest)
