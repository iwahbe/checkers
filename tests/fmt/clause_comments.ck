# clause_comments.ck — a comment on its own line before a line belongs to that
# line's block, also when a signature's clause opened a block just before it.
module clause_comments

# The body's first comment, after a `match` clause: at the body's level.
fn first p -> r : p~(Nat, Nat), r~Nat,
                  match p
                      (a, _) -> r == a
    # The first part.
    match p
        (a, _) -> a

# A comment first in the clause's own block: at its arms.
fn second p -> r : p~(Nat, Nat), r~Nat,
                   match p
                    # The second part.
                    (_, b) -> r == b
  # Indented by the body.
  match p
      (_, b) -> b

# After a precondition's `match`.
fn pred n -> r : n~Nat, r~Nat,
                 match n
                     0 -> False
                     _ -> True
      # One less.
      n - 1

# A lemma: its `ensures` after a precondition's `match`.
lemma positive n : n~Nat,
                   match n
                       0 -> False
                       _ -> True
        # The statement.
    ensures n > 0
    proof
        auto

# Inside a class and an instance.
class Peel s
    fn peel xs -> r : xs~s, r~Option s,
                      match r
                          None   -> True
                          Some _ -> True
          # Defaults to nothing.
          None

instance Peel (List a)
    fn peel xs -> r : xs~List a, r~Option (List a),
                      match r
                          None   -> True
                          Some _ -> True
         # Its tail.
        match xs
            []        -> None
            _ :: rest -> Some rest

# A `do` block after a clause.
fn both a b -> r : a~Option Nat, b~Option Nat, r~Option Nat,
                   match r
                       None   -> True
                       Some _ -> True
    do
          # Both, or nothing.
        x <- a
        y <- b
        Some (x + y)
