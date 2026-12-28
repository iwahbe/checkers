module unloaded_importers.by_qualifier

import unloaded_importers
import std.string (format)

# As in `unloaded_importers.in_comment`.
export fn uses -> s : s~String
    format"{unloaded_importers.in_template + unloaded_importers.after_qualifier}"

export fn through -> t : t~unloaded_importers.Through
    unloaded_importers.Through.InsideThrough
