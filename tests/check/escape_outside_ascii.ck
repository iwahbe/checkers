module escape_outside_ascii

import std.string (format)

let S = "\é"
let C = c'\é'
let B = '\é'
let Y = b"\é"
let T = format"\é"
let W = "\😀 after"
let X = "\x1é"
let U = "\ué"
