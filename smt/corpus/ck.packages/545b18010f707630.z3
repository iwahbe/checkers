;; work 1059
sat
((|#name#1| (seq.unit 2))
 (|#ps#0| (|#std.collection.list.Cons|
  (|#ck.packages.Package|
    (seq.unit 3)
    (seq.unit 4)
    (as |#std.collection.list.Nil| (|#std.collection.list.List| (Seq Int)))
    (|#ck.manifest.PinnedPath| (seq.unit 8)))
  (as |#std.collection.list.Nil|
      (|#std.collection.list.List| |#ck.packages.Package|)))))
