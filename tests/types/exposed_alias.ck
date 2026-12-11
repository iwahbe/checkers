# An exported alias's definition and an exported constant's type name only
# exported declarations (E0374).
module exposed_alias

record Hidden
    n~Int

fn small x -> r : x~Int, r~Bool
    x < 10

export type Shown = h~Hidden

export type Small = n~Int, small n

export let MADE = Hidden 1

export let FINE = 3
