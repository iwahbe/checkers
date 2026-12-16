module class_fn_dependent_result

# A class's function whose types mention its parameters, as any
# signature's may: the dictionary's field depends on them, and so does each
# call's type, through an instance or a clause.

record Box n : n~Int, n > 0
    tag~Int

record Tagged n : n~Int
    tag~Int

class C a
    fn f n x -> r : n~Int, n > 0, x~a, r~Box n
    fn by_box n b -> r : n~Int, n > 0, b~Box n, r~a
    fn by_fn g x -> r : g~(n~Int -> Tagged (n + 1)), x~a, r~Int

instance C Bool
    fn f n x -> r : n~Int, n > 0, x~Bool, r~Box n
        Box 0
    fn by_box n b -> r : n~Int, n > 0, b~Box n, r~Bool
        True
    fn by_fn g x -> r : g~(n~Int -> Tagged (n + 1)), x~Bool, r~Int
        (g 1).tag

instance C Int
    fn f k x
        Box x
    fn by_box k b
        b.tag
    fn by_fn g x
        (g x).tag

fn by_instance x -> r : x~Bool, r~Box 3
    f 3 x

fn by_class x -> r : x~Int, r~Box 3
    C.f 3 x

fn by_clause x -> r : C a, x~a, r~Box 3
    f 3 x

fn given b -> r : b~Box 2, r~Int
    by_box 2 b

fn passed x -> r : x~Int, r~Int
    by_fn (\n -> Tagged n) x

lemma by_class_keeps_tag
    ensures (by_class 7).tag == 7
lemma given_reads_tag
    ensures given (Box 5) == 5
lemma passed_function_tags
    ensures passed 4 == 4

fn wrong_result x -> r : x~Bool, r~Box 4
    f 3 x

fn wrong_argument b -> r : b~Box 2, r~Int
    by_box 3 b

fn same n -> r : n~Int, r~Tagged n
    Tagged n

fn wrong_function x -> r : x~Int, r~Int
    by_fn same x
