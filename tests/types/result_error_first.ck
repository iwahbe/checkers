# `Result` takes its error first, so `Result e` is a type constructor of
# one parameter: an instance of a class over one maps the value, and the
# error stays as it is.
module result_error_first

class Mappable f
    fn map_over g x -> r : g~(a -> b), x~f a, r~f b

instance Mappable (Result e)
    fn map_over g x
        match x
            Ok v  -> Ok (g v)
            Err e -> Err e

fn bump r -> s : r~Result String Int, s~Result String Int
    map_over (\n -> n + 1) r

lemma bump_adds_to_ok
    ensures bump (Ok 1) == Ok 2
lemma bump_keeps_err
    ensures bump (Err "no") == Err "no"

# A `do` block keeps the error, the first parameter, and binds the value.
fn twice r -> s : r~Result String Int, s~Result String Int
    do
        x <- r
        Ok (2 * x)

lemma twice_doubles_ok
    ensures twice (Ok 4) == Ok 8

fn other_error r -> s : r~Result String Int, s~Result Int Int
    do
        x <- r
        Ok x
