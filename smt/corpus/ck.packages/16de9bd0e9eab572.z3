;; work 1213
sat
((|#read#2| (|#std.prelude.Ok|
  (|#ck.manifest.Manifest|
    (seq.unit 2)
    (|#ck.manifest.Version| 0 7719 21238)
    (as |#std.prelude.Nil| (|#std.prelude.List| |#ck.manifest.Dep|)))))
 (|#lock_read#5| ((as |#std.prelude.Err|
     (|#std.prelude.Result| (Seq Int)
                            (|#std.prelude.List| |#ck.manifest.Locked|)))
  (seq.unit 3))))
