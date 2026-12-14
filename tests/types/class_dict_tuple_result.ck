module class_dict_tuple_result

# A dictionary's function returns a tuple at a sort written nowhere else;
# reading its parts needs that sort declared, beside two other tuples
# that end in `s`.
class Part s
    fn part xs -> r : xs~s, r~(s, s)

fn with_int xs -> r : Part s, xs~s, r~(Int, s)
    (0, xs)

fn with_bool xs -> r : Part s, xs~s, r~(Bool, s)
    (True, xs)

fn less xs -> n : Part s, xs~s, n~Nat
    let (k, _) = with_int xs
    let (b, _) = with_bool xs
    if b and k > 0 then k - 1 else 0
