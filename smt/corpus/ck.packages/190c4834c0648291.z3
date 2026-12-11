;; work 7515
sat
((|#todo#1| (let ((a!1 (|#ck.packages.Need|
             (|#ck.manifest.Dep|
               (seq.unit 8)
               (|#ck.manifest.Path| (seq.unit 8)))
             (seq.unit 8)
             (seq.unit 8))))
  (|#std.prelude.Cons|
    a!1
    (as |#std.prelude.Nil| (|#std.prelude.List| |#ck.packages.Need|)))))
 (|#nodes#2| (as |#std.prelude.Nil| (|#std.prelude.List| |#ck.packages.Node|)))
 (|#placed#12| (|#std.prelude.Ok|
  (tuple2 (as seq.empty (Seq Int)) (|#ck.manifest.PinnedPath| (seq.unit 8)))))
 (|#read#18| (|#std.prelude.Ok|
  (|#ck.manifest.Manifest|
    (seq.unit 8)
    (|#ck.manifest.Version| 281 7719 21238)
    (as |#std.prelude.Nil| (|#std.prelude.List| |#ck.manifest.Dep|))))))
