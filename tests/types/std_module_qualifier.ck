# A qualifier naming a standard library module that isn't imported: the
# help gives the module's import, wherever it sits under `std`, even when
# another module declares a value of that name.
module std_module_qualifier

fn by_list s -> r : s~String, r~Nat
    list.size s

fn by_array xs -> r : xs~List Nat, r~Nat
    array.size xs

fn by_map xs -> r : xs~List Nat, r~Nat
    map.size xs

fn by_set xs -> r : xs~List Nat, r~Nat
    set.size xs

fn by_string -> s : s~String
    string.from_chars []
