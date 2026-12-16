# Link reference definitions: read one after another to the end of the
# text, each at least a byte; what isn't one stays text.
module markdown_definitions

import std.markdown (Definition)
import std.markdown
import std.collection.list

fn labels text -> r : text~String, r~List String
    list.map (\d -> d.label) (markdown.parse text).definitions

lemma labels_holds
    ensures labels "" == []
lemma markdown_to_html_parse
    ensures markdown.to_html (markdown.parse "") == ""
lemma labels_2
    ensures labels "[a]: /u" == ["a"]
lemma labels_3
    ensures labels "[a]: /u\n[b]: /v \"t\"\n[a]: /w\n" == ["a", "b", "a"]
lemma markdown_to_html_parse_2
    ensures markdown.to_html (markdown.parse "[a]: /u\n[b]: /v \"t\"\n[a] [b]") == "<p><a href=\"/u\">a</a> <a href=\"/v\" title=\"t\">b</a></p>\n"
lemma labels_4
    ensures labels "[a]:" == []
lemma markdown_to_html_parse_3
    ensures markdown.to_html (markdown.parse "[a]:") == "<p>[a]:</p>\n"
lemma labels_5
    ensures labels "[]: /u" == []
lemma labels_6
    ensures labels "[a]: /u \"t\" x" == []
lemma labels_7
    ensures labels "[a]: /u\n\"t\" x" == ["a"]
lemma markdown_to_html_parse_4
    ensures markdown.to_html (markdown.parse "[a]: /u\n\"t\" x") == "<p>&quot;t&quot; x</p>\n"
lemma labels_8
    ensures labels "[a]: /u\nb\n=" == ["a"]
lemma markdown_to_html_parse_5
    ensures markdown.to_html (markdown.parse "[a]: /u\nb\n=") == "<h1>b</h1>\n"
