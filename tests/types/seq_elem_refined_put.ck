module seq_elem_refined_put

# A function that puts a `String` into its sequence gives a `List String`,
# never a `List Name`, though it is passed a `List Name`.

type Name = s~String, len s > 0

class Build s
    type Item
    fn single x -> r : x~Item, r~s

instance Build (List a)
    type Item = a
    fn single x
        [x]

fn blank xs -> r : Build t, Build.Item t == String, xs~t, r~t
    Build.single ""

export fn expected xs -> r : xs~List Name, r~List Name
    blank xs

export fn through_let xs -> r : xs~List Name, r~List Name
    let ys = blank xs
    ys

export fn widened xs -> r : xs~List Name, r~List String
    blank xs
