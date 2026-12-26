module debug_applied_type

# A field whose type is a type constructor parameter applied (`x~f Int`)
# shows as the type it is where the value is made, whatever `f` stands for: a
# type, one given some of its arguments, or a function.

import std.io (Io)
import std.string (debug)
import std.system (System, ExitCode, Success)
import std.terminal

export record Compose f g a : f~(Type -> Type), g~(Type -> Type)
    inner~f (g a)

enum Up f : f~(Type -> Type)
    End x : x~f Int
    To u  : u~Up (Compose List f)

record At f : f~(Type -> Type)
    x~f String

record Beside f : f~(Type -> Type)
    x~f String
    n~Int

export record Wrap a
    a~a

export record Two a b
    a~a
    b~b

enum Vec a n : a~Type, n~Nat
    One x : x~a

fn pick b -> r : b~Bool, r~Type
    if b then String else Bytes

fn choose b -> r : b~Bool, r~(Type -> Type)
    if b then List else Option

# A type constructor may take a value.
record ByValue p b : p~(Bool -> Type), b~Bool
    x~p b
    n~Int

record ByField p : p~(Bool -> Type)
    b~Bool
    x~p b

record ByNumber f : f~(Nat -> Type)
    x~f 3

record Chosen
    b~Bool
    x~choose b String

record Elems s : Seq s, s~Type
    xs~s
    first~Option (Seq.Elem s)

fn up u -> r : u~(), r~Up List
    To (End (Compose [[1]]))

fn at_list u -> r : u~(), r~At List
    At ["a"]

fn at_wrap u -> r : u~(), r~At Wrap
    At (Wrap "a")

fn at_two u -> r : u~(), r~Beside (Two Int)
    Beside (Two 1 "a") 2

fn at_fn u -> r : u~(), r~Beside (\a -> List (Option a))
    Beside [Some "a"] 2

fn at_first u -> r : u~(), r~Beside (\a -> Two a Int)
    Beside (Two "a" 1) 2

fn at_both u -> r : u~(), r~Beside (\a -> Two a a)
    Beside (Two "a" "b") 2

fn at_chosen u -> r : u~(), r~Beside (choose True)
    Beside ["a"] 2

fn by_value u -> r : u~(), r~ByValue pick True
    ByValue "a" 1

fn by_field u -> r : u~(), r~ByField pick
    ByField True "a"

fn by_number u -> r : u~(), r~ByNumber (Vec String)
    ByNumber (One "a")

fn elems u -> r : u~(), r~Elems (List String)
    Elems ["a"] (Some "a")

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        terminal.print_line (debug (up ())) t
        terminal.print_line (debug (at_list ())) t
        terminal.print_line (debug (at_wrap ())) t
        terminal.print_line (debug (at_two ())) t
        terminal.print_line (debug (at_fn ())) t
        terminal.print_line (debug (at_first ())) t
        terminal.print_line (debug (at_both ())) t
        terminal.print_line (debug (at_chosen ())) t
        terminal.print_line (debug (by_value ())) t
        terminal.print_line (debug (by_field ())) t
        terminal.print_line (debug (by_number ())) t
        terminal.print_line (debug (Chosen True ["a"])) t
        terminal.print_line (debug (elems ())) t
        pure Success

lemma shown_when_compiling
    ensures debug (up ()) == "To (End (Compose [[1]]))"
