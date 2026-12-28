# What the prover knows of strings and their bytes holds together: some value
# meets each lemma's premises, so none is proved.
module string_facts_consistent

import std.utf8

record Holds
    text~String
    more~List String

lemma two_bytes s : s~String, len s == 1, len s.bytes == 2, s.bytes[0] == 0xC3, s.bytes[1] == 0xA9
    ensures False

lemma from_bytes b s : b~Bytes, valid_utf8 b, s~String, s == String b, len s < len b
    ensures False

lemma in_record h : h~Holds, len h.text.bytes == 3, len h.text == 1, h.more == [h.text, "é"]
    ensures False

lemma function_result f s : f~(String -> String), s~String, f s == "é", len (f s).bytes == 2
    ensures False

lemma appended a b : a~String, b~String, utf8.encode (a ++ b) == b"\xC3\xA9a", len a == 1
    ensures False

lemma one_character s c rest : s~String, c~Char, rest~String, uncons s == Some (c, rest), len rest == 0, len s.bytes == 3
    ensures False
