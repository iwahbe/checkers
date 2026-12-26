module d2

import d2lib

lemma uses n : n~Nat, n > 5
    ensures d2lib.big n > 3
