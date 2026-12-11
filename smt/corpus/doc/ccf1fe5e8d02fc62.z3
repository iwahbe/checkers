;; work 1412
sat
((|#read#2| (|#std.prelude.Ok| (as seq.empty (Seq Int))))
 (|#man#4| (let ((a!1 (|#std.prelude.Cons|
             (|#ck.manifest.Dep|
               (seq.unit 3)
               (|#ck.manifest.Path| (seq.unit 5)))
             (as |#std.prelude.Nil| (|#std.prelude.List| |#ck.manifest.Dep|)))))
  (|#std.prelude.Ok|
    (|#ck.manifest.Manifest|
      (seq.unit 2)
      (|#ck.manifest.Version| 0 7719 21238)
      a!1))))
 (|#resolved#7| (|#std.prelude.Ok|
  (|#ck.packages.Build|
    (|#ck.manifest.Manifest|
      (seq.unit 4)
      (|#ck.manifest.Version| 0 0 0)
      (as |#std.prelude.Nil| (|#std.prelude.List| |#ck.manifest.Dep|)))
    (as |#std.prelude.Nil| (|#std.prelude.List| |#ck.packages.Package|))))))
