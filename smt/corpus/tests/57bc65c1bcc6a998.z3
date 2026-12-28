;; work 18789
sat
((|#out#4| (|#std.proc.Output| 124 (as seq.empty (Seq Int)) (as seq.empty (Seq Int))))
 (|#written#5| (|#std.collection.list.Cons|
  (as seq.empty (Seq Int))
  |#std.collection.list.Nil|))
 (|#kept#7| (let ((a!1 (|#tests.Kept| false
                          (seq.++ (seq.unit 112) (seq.unit 116))
                          (as seq.empty (Seq Int))
                          (seq.++ (seq.unit 101)
                                  (seq.++ (seq.unit 112) (seq.unit 116))))))
  (|#std.core.Some| a!1))))
