;; work 1131
sat
((|#read#2| (|#std.prelude.Ok| (as seq.empty (Seq Int))))
 (|#man#4| (let ((a!1 (|#std.prelude.Cons|
             (|#ck.manifest.Dep|
               (seq.unit 3)
               (|#ck.manifest.Path| (seq.unit 4)))
             |#std.prelude.Nil|)))
  (|#std.prelude.Ok|
    (|#ck.manifest.Manifest|
      (seq.unit 2)
      (|#ck.manifest.Version| 0 7719 21238)
      a!1)))))
