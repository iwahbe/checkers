module function_counterexample

# A function in a counterexample is shown as `<function>`, wherever it is.

record Handler
    name~Int
    run~Nat -> Int

type Choice
    Plain Int
    Call (Int -> Bool)

lemma field h : h~Handler
    ensures h != Handler h.name h.run

lemma argument c : c~Choice
    ensures c != Call (\x -> x > 0)

lemma variable f x : f~(Int -> Int), x~Int
    ensures f x == x

lemma curried f : f~(Int -> Int -> Int)
    ensures f 1 2 == 3

lemma in_list fs : fs~List (Int -> Int)
    ensures fs == []

lemma in_option o : o~Option (Int -> Int)
    ensures o == None

lemma in_tuple p : p~(Int, Int -> Int)
    ensures p.0 == 0

lemma in_array xs : xs~Array (Int -> Int)
    ensures array.len xs == 0
