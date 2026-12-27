# A type equation says what a header's class's type is where only the class
# with the header is in scope.
module header_class_type_equation

class Has s
    type Elem

class Low s : Has s
    fn one x -> r : x~Has.Elem s, r~s
    fn top x -> r : x~s, r~Has.Elem s

fn known x -> r : Low s, Has.Elem s == U8, x~U8, r~s
    one (if x == 255 then 0 else x + 1)

fn read x -> r : Low s, Has.Elem s == Int, x~s, r~Int
    top x + 1

fn two x -> r : Low s, Low t, Has.Elem s == Has.Elem t, x~s, r~t
    one (top x)

fn differ x -> r : Low s, Low t, x~s, r~t
    one (top x)
