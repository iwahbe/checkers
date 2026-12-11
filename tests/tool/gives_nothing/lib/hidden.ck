module hidden

# A type only this package can name.
internal abstract enum Secret
    Secret n : n~Int

# Lets this package's other modules compare a `Secret`.
instance Eq Secret

internal fn make n -> s : n~Int, s~Secret
    Secret n
