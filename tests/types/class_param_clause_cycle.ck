module class_param_clause_cycle

# Clauses on classes' parameters can't go round: a dictionary would hold
# itself.

class Left a : Right a
    fn left x -> r : x~a, r~Int

class Right a : Left a
    fn right x -> r : x~a, r~Int

class Selfish a : Selfish a
    fn selfish x -> r : x~a, r~Int
