module unit_statements

# #527: `Unit` calls may stand alone; the type checker (M1) rejects non-Unit ones.
fn greet log
    note "hello" log
    note "world" log
    let _ = compute 1
    0
