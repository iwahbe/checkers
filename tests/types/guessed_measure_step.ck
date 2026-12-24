# The measures guessed are tried in steps: where one of the first shows
# that a function terminates, the next ones aren't looked at.
module guessed_measure_step

# A type that holds itself at a larger argument.
enum Nest a
    Flat x : x~a
    Deep n : n~Nest (List a)

fn loop n k -> r : n~Nest Int, k~Nat, r~Nat
    if k > 0 then loop n (k - 1) else 0
