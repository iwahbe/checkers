module resource_type_grows

import std.files (File)
import std.io (Io)

# A type that holds itself at ever larger types is a resource where one of
# those types is: `Made f a` holds an `f a`, an `f (f a)`, and so on.

enum Twice f a : f~(Type -> Type), a~Type
    Both x : x~f (f a)

enum Made f a : f~(Type -> Type), a~Type
    Bare
    Make head next : head~f a, next~Made (Twice f) a

# Fine: no `Nat` in lists of lists is a resource.
fn plain m -> r : m~Made List Nat, r~(Made List Nat, Made List Nat)
    (m, m)

# E0401: `a` is one.
fn of_file m -> r : m~Made List File, r~(Made List File, Made List File)
    (m, m)

enum Open a : a~Type
    Opened file x : file~File, x~a

# E0401: `f` always makes one.
fn of_open m -> r : m~Made Open Nat, r~(Made Open Nat, Made Open Nat)
    (m, m)

# The parameters change places, so a resource in either is found.
enum Swap f g a : f~(Type -> Type), g~(Type -> Type), a~Type
    Stop
    Swap head next : head~f a, next~Swap g (Twice f) a

fn plain_swap m -> r : m~Swap List Option Nat, r~(Swap List Option Nat, Swap List Option Nat)
    (m, m)

# E0401: `g` is `f` one level down.
fn of_swap m -> r : m~Swap List Open Nat, r~(Swap List Open Nat, Swap List Open Nat)
    (m, m)

enum Files f : f~(Type -> Type)
    End
    More head next : head~f File, next~Files (Twice f)

# E0401: an `f File` is one here, though neither `Files` nor `List` is.
fn of_files m -> r : m~Files List, r~(Files List, Files List)
    (m, m)

# Fine: an action holds none of what it gives, so an `f File` is none here.
fn of_actions m -> r : m~Files Io, r~(Files Io, Files Io)
    (m, m)

enum Count f n : f~(Type -> Type), n~Nat
    Zero
    OneMore head next : head~f Nat, next~Count f (n + 1)

# Fine: the number grows, and no `List Nat` is a resource.
fn count m -> r : m~Count List 0, r~(Count List 0, Count List 0)
    (m, m)

enum Inner t f a : t~((Type -> Type) -> Type -> Type), f~(Type -> Type), a~Type
    Inner x : x~t (t f) a

enum Tower t a : t~((Type -> Type) -> Type -> Type), a~Type
    Top
    Level head next : head~t List a, next~Tower (Inner t) a

fn plain_tower m -> r : m~Tower Twice Nat, r~(Tower Twice Nat, Tower Twice Nat)
    (m, m)

# E0401: a list of lists of files is one.
fn of_tower m -> r : m~Tower Twice File, r~(Tower Twice File, Tower Twice File)
    (m, m)
