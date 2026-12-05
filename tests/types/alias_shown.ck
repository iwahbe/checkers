module alias_shown

# A type in a message is shown as the program wrote it: an alias by its name
# and arguments, expected or found, not the type it stands for.

type Name = s~String

type Pairs a = xs~List (a, a)

fn expected_alias x -> r : x~Int, r~Name
    x

fn found_alias n -> r : n~Name, r~Int
    n

fn with_args x -> r : x~Int, r~Pairs Int
    x

fn inside xs -> r : xs~List Name, r~List Int
    xs

fn by_number -> r : r~Name
    3

fn by_operator n -> r : n~Name, r~Int
    n * 2
