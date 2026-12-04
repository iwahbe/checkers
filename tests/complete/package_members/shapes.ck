module package_members.shapes

export fn area w h -> a : w~Nat, h~Nat, a~Nat
    w * h

internal fn twice x -> y : x~Nat, y~Nat
    x + x

fn hidden x -> y : x~Nat, y~Nat
    x
