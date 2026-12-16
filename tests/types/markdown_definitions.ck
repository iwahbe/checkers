# Link reference definitions: read one after another to the end of the
# text, each at least a byte; what isn't one stays text.
module markdown_definitions

import std.markdown (Definition)
import std.markdown
import std.collection.list

fn labels text -> r : text~String, r~List String
    list.map (\d -> d.label) (markdown.parse text).definitions

lemma no_labels_in_empty
    ensures labels "" == []
lemma empty_renders_empty
    ensures markdown.to_html (markdown.parse "") == ""
lemma one_definition_label
    ensures labels "[a]: /u" == ["a"]
lemma repeated_labels_kept
    ensures labels "[a]: /u\n[b]: /v \"t\"\n[a]: /w\n" == ["a", "b", "a"]
lemma definitions_resolve_links
    ensures markdown.to_html (markdown.parse "[a]: /u\n[b]: /v \"t\"\n[a] [b]") == "<p><a href=\"/u\">a</a> <a href=\"/v\" title=\"t\">b</a></p>\n"
lemma no_destination_no_label
    ensures labels "[a]:" == []
lemma no_destination_paragraph
    ensures markdown.to_html (markdown.parse "[a]:") == "<p>[a]:</p>\n"
lemma empty_label_rejected
    ensures labels "[]: /u" == []
lemma trailing_text_no_label
    ensures labels "[a]: /u \"t\" x" == []
lemma bad_title_line_kept
    ensures labels "[a]: /u\n\"t\" x" == ["a"]
lemma bad_title_line_paragraph
    ensures markdown.to_html (markdown.parse "[a]: /u\n\"t\" x") == "<p>&quot;t&quot; x</p>\n"
lemma definition_before_setext
    ensures labels "[a]: /u\nb\n=" == ["a"]
lemma setext_after_definition
    ensures markdown.to_html (markdown.parse "[a]: /u\nb\n=") == "<h1>b</h1>\n"
