module axiom_record_argument

# What a call promises of a `Held Pos` isn't known of every `Held Int`.
type Pos = n~Int, n > 0

record Held a
    it~a

fn open h -> y : h~Held Pos, y~Pos
    h.it

fn pass h -> y : h~Held Pos, y~Pos
    open h

# Not at `n = 0`.
lemma wrong n : n~Int
    ensures (if n > 0 then pass (Held n) else n) == n and n > 0
