# A type holds a resource where a type constructor it is given makes one of
# its fields one, where a class's type at an instance is one, and where a
# constructor's type equation says so.
module resource_type_applied

import std.files (File)

record Applied f : f~Type -> Type
    x~f File

record Both f a : f~Type -> Type, a~Type
    x~f a

class Opens t
    type Opened
    fn open x -> r : x~t, r~Opened

class Keeps t
    type Kept
    fn keep x -> r : x~own t, r~Kept

instance Opens (List a)
    type Opened = Option a
    fn open x
        None

record Holder t : Opens t
    x~Opens.Opened t

enum Tagged t
    Wrap x : x~a, t == Option a

# Fine: no resource.
fn no_resource x -> r : x~Both Option Int, r~(Both Option Int, Both Option Int)
    (x, x)

record Chosen
    b~Bool
    x~(if b then List else Option) Int

fn no_resource_chosen x -> r : x~Chosen, r~(Chosen, Chosen)
    (x, x)

# Errors.
fn by_constructor x -> r : x~Applied Option, r~(Applied Option, Applied Option)
    (x, x)

fn by_class_type x -> r : x~Opens.Opened (List File), r~(Opens.Opened (List File), Opens.Opened (List File))
    (x, x)

fn by_clause x -> r : x~Holder (List File), r~(Holder (List File), Holder (List File))
    (x, x)

fn by_equation f -> r : f~File, r~(Tagged (Option File), Tagged (Option File))
    let x = Wrap f
    (x, x)

fn by_variable x -> r : x~own (f Int), r~(Option (f Int), Option (f Int))
    let y = Some x
    (y, y)

fn by_own_class_type x -> r : Keeps t, x~own t, r~(Keeps.Kept t, Keeps.Kept t)
    let y = Keeps.keep x
    (y, y)
