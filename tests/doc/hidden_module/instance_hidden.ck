# instance_hidden.ck — An instance at a type only this package can name.
module instance_hidden

internal abstract enum Secret
    Secret n : n~Int

instance Eq Secret
