;; work 1572
sat
((|#read#2| (|#std.prelude.Ok|
  (|#ck.manifest.Manifest|
    (seq.unit 2)
    (|#ck.manifest.Version| 0 7719 21238)
    (as |#std.prelude.Nil| (|#std.prelude.List| |#ck.manifest.Dep|)))))
 (|#lock_read#5| (|#std.prelude.Ok|
  (as |#std.prelude.Nil| (|#std.prelude.List| |#ck.manifest.Locked|))))
 (|#reached#8| ((as |#std.prelude.Err|
     (|#std.prelude.Result| (Seq Int) (|#std.prelude.List| |#ck.packages.Node|)))
  (seq.unit 4))))
