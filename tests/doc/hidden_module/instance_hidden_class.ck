# instance_hidden_class.ck — An instance of a class only this package can name.
module instance_hidden_class

import hidden_class (Choose)

instance Choose Int
    fn choose -> r
        3
