module lambda_param_refined

# A lambda's parameter has the refinement of its type even when that type is
# only known from a later argument: `c` here is a `Char`, so `from_char c`
# meets its precondition (found while writing std.string's checks, M18).
import std.collection.list
import std.string

fn dotted_all cs -> s : cs~List Char, s~String
    string.join "" (list.map (\c -> string.from_char c ++ ".") cs)

lemma dotted_all_holds
    ensures dotted_all [c'a', c'é'] == "a.é."
lemma string_join_list
    ensures string.join "" (list.map (\c -> string.from_char c ++ ".") (list.from "aé")) == "a.é."
lemma string_concat_map_from_char
    ensures string.concat_map (\c -> string.from_char c ++ ".") "aé" == "a.é."
