module actor_demo

# An account actor whose balance never goes negative; messages run in order.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.actor
import std.actor (Actor)
import std.cown (Sched)
import std.terminal
import std.terminal (Term)
import std.string (debug)

type Balance = n~Nat

fn deposit k b -> r : k~Nat, b~Balance, r~Balance
    b + k

fn withdraw k b -> r : k~Nat, b~Balance, r~Balance
    if k <= b then b - k else b

# A message is a function from the old balance to the new one, so it can't
# print: the report is a behaviour on the actor's cown, scheduled after the
# messages sent before it.
fn report acct term sched -> r : acct~Actor Balance, term~Term, sched~Sched, r~Io Unit
    when b = acct.state using sched
        do
            terminal.print_line ("balance " ++ debug b) term
            pure b

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term, sched } = sys
        acct <- actor.new 10 sched
        actor.send acct (deposit 5) sched
        actor.send acct (withdraw 30) sched
        actor.send acct (withdraw 12) sched
        report acct term sched
        pure Success
