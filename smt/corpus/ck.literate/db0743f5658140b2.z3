;; work 10464
sat
((|#s#1| (let ((a!1 (seq.++ (seq.unit 99)
                   (seq.unit 111)
                   (seq.unit 109)
                   (seq.unit 112)
                   (seq.unit 105)
                   (seq.unit 108)
                   (seq.unit 101)
                   (seq.unit 95)
                   (seq.unit 102)
                   (seq.unit 97)
                   (seq.unit 105)
                   (seq.unit 108))))
  (|#ck.literate.Sample|
    a!1
    a!1
    a!1
    (as |#std.collection.list.Nil|
        (|#std.collection.list.List| (|#std.core.Pair| (Seq Int) Int)))
    a!1)))
 (|#ran#8| (let ((a!1 (seq.++ (seq.unit 99)
                   (seq.unit 111)
                   (seq.unit 109)
                   (seq.unit 112)
                   (seq.unit 105)
                   (seq.unit 108)
                   (seq.unit 101)
                   (seq.unit 95)
                   (seq.unit 102)
                   (seq.unit 97)
                   (seq.unit 105)
                   (seq.unit 108))))
  (|#std.core.Ok| (|#std.proc.Output| 1 a!1 a!1))))
 (|#c#0| (|#ck.literate.Compiler|
  (as seq.empty (Seq Int))
  (as seq.empty (Seq Int))
  (as |#std.collection.list.Nil| (|#std.collection.list.List| (Seq Int))))))
