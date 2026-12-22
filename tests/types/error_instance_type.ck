module error_instance_type

# An instance whose type for a class's type is an error: a lemma that
# reaches the instance only by its dictionary is set aside, never run.

class Bundle s
    type Part : Bundle Part
    fn part x -> r : x~s, r~Part
    fn count x -> n : x~s, n~Int

instance Bundle (List a)
    type Part = List
    fn part x
        x
    fn count x
        1

fn inner x -> r : Bundle s, x~s, r~Int
    count (part x)

lemma by_dictionary
    ensures inner [1] == 1
