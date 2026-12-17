module check_declaration

fn double x -> r : x~Int, r~Int
    x + x

check double 2 == 4

lemma doubles_two
    ensures double 2 == 4
