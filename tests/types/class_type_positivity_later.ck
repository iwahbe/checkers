module class_type_positivity_later

# An instance in a module that imports the class and the type holding its type.

import class_type_positivity_lib (Carrier, W, Sealed)

export enum K
    K

export enum L
    L

export enum M
    M

instance Carrier K
    type C = W K -> Int

instance Carrier L
    type C = Sealed L

instance Carrier M
    type C = List (W M)
