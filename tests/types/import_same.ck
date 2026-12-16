# One declaration imported twice, by two routes or by one: no clash.
module import_same

import import_same.a (x)
import import_same.r (x)
import import_same.a (x)
export import import_same.r (x)

lemma holds
    ensures x == 1
