# A string has no more characters than bytes, and at most four bytes for each
# character, so the length of one bounds the other's.
module string_length_bounds

lemma at_most_bytes s : s~String
    ensures len s <= len s.bytes

lemma at_most_four s : s~String, len s == 1
    ensures len s.bytes <= 4

lemma no_characters s : s~String, len s == 0
    ensures s == ""

# A character can take all four bytes.
lemma at_most_three s : s~String, len s == 1
    ensures len s.bytes <= 3

# No string has bytes and no characters.
lemma impossible s : s~String, len s == 0, s != ""
    ensures False
