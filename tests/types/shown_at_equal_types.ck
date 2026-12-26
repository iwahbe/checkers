module shown_at_equal_types

# A value is shown alike at every type equal to its own, and at every weaker
# one, however its refinement is written: to the prover (`…_agree`) and when
# run (`…_run`).

import std.string (debug)
import std.collection.array

type Small = n~Int, 0 <= n, n < 256
type Half = n~Nat, n * 2 < 512
type Below k = n~Nat, n < k
type Letter = c~Char, c >= c'a', c <= c'z'

fn as_small xs -> r : xs~Array Small, r~String
    debug xs

fn as_half xs -> r : xs~Array Half, r~String
    debug xs

fn as_below xs -> r : xs~Array (Below 256), r~String
    debug xs

fn as_int xs -> r : xs~Array Int, r~String
    debug xs

lemma small_agree xs : xs~Bytes
    ensures as_small xs == debug xs

lemma half_agree xs : xs~Bytes
    ensures as_half xs == debug xs

lemma below_agree xs : xs~Bytes
    ensures as_below xs == debug xs

lemma int_agree xs : xs~Bytes
    ensures as_int xs == debug xs

lemma array_run
    ensures [as_small b"a", as_half b"a", as_below b"a", as_int b"a", debug b"a"] == ["[97]", "[97]", "[97]", "[97]", "[97]"]

lemma empty_run
    ensures [as_small b"", as_int b"", debug b""] == ["[]", "[]", "[]"]

# Inside another type, and through a type constructor parameter.
fn in_list xs -> r : xs~List (Option (Array Small)), r~String
    debug xs

fn at_byte xs -> r : xs~f U8, r~String
    debug xs

fn at_small xs -> r : xs~f Small, r~String
    debug xs

lemma in_list_agree xs : xs~List (Option Bytes)
    ensures in_list xs == debug xs

lemma in_list_run
    ensures in_list [Some b"a"] == debug [Some b"a"]

lemma applied_agree xs : xs~Bytes
    ensures at_byte xs == at_small xs

lemma applied_run
    ensures at_byte b"a" == at_small b"a"

# Through a type equation.
enum IsBytes t : t~Type
    IsBytes : t == Bytes

fn cast e -> r : e~IsBytes Bytes, r~IsBytes (Array Small)
    e

fn show_bytes xs -> r : xs~Bytes, r~String
    debug xs

fn by_type e x -> r : e~IsBytes t, x~t, r~String
    match e
        IsBytes -> debug x

fn by_equation e x -> r : e~IsBytes t, x~t, r~String
    match e
        IsBytes -> show_bytes x

fn small -> r : r~Array Small
    b"a"

lemma equation_agree e x : e~IsBytes t, x~t
    ensures by_type e x == by_equation e x
    proof
        match e
            IsBytes -> auto

lemma equation_run
    ensures by_type (cast IsBytes) small == by_equation (cast IsBytes) small

# A class's type.
class Held a
    type Kept
    fn kept x -> r : x~a, r~Kept

record First
    n~Int

record Second
    n~Int

instance Held First
    type Kept = Bytes
    fn kept x
        b"a"

instance Held Second
    type Kept = Array Small
    fn kept x
        b"a"

fn show_kept x -> r : Held a, x~a, r~String
    debug (kept x)

lemma class_type_run
    ensures show_kept (First 1) == show_kept (Second 1)

# Numbers and characters.
fn letter_as_char c -> r : c~Letter, r~String
    debug (the Char c)

lemma letter_agree c : c~Letter
    ensures letter_as_char c == debug c

lemma letter_run
    ensures letter_as_char c'a' == "97" and debug (the Letter c'a') == "97"
