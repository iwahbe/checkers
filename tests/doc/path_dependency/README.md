# uses_path

A package with a path dependency: its code blocks may import the
dependency's modules, and its own modules that do.

```
#! import main
lemma four_is_four
    ensures main.four == 4
```
