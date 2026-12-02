/-
================================================================================
Chapter 8 — IO, `do` notation, and running compiled code         (⏱ ~6 min)
================================================================================

Lean is a *pure* functional language: the result of a function depends only on
its arguments.  Effects are tracked in the type system by monads, exactly as in
Haskell.  `IO α` is the monad of side effects; the `do` notation desugars to
`bind`/`>>=`.  Pure code cannot perform IO, which is why the same definitions
you use in proofs are never "impure".
-/

namespace Effects

open IO

-- A pure computation: no side effects possible, fully deterministic.
def primesBelow (limit : Nat) : List Nat :=
  (List.range limit).filter fun n =>
    n ≥ 2 && ((List.range n).drop 2).all (fun d => n % d != 0)

#eval primesBelow 30

-- `do` sequences effects.  `←` is monadic bind; `let mut`, `for`, and `if`
-- are all just sugar over `bind` and `pure`.
def greet : IO Unit := do
  let names := ["Ada", "Alan", "Grace"]
  for name in names do
    IO.println s!"Hello, {name}!"
  let mut total := 0
  for n in [1, 2, 3, 4, 5] do
    total := total + n
  IO.println s!"total = {total}"

#eval greet

-- The monadic structure is explicit when you want it: `mapM` sequences a list
-- of actions into an action producing a list of results.
def compute : IO (List Nat) :=
  (List.range 5).mapM fun i => do
    IO.println s!"computing {i}²"
    pure (i * i)

#eval compute

/- ---------------------------------------------------------------------------
  Compiled, native code — not an interpreter
--------------------------------------------------------------------------- -/

-- The *same* pure functions are compiled by Lean's backend (through C) into
-- efficient native code.  `#eval` interprets; the executable `lake exe` runs
-- compiled code.  See `Main.lean` and the README for the build command.
def fib (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

-- Uncomment to watch it be fast even though it is interpreted here:
-- #eval fib 30

end Effects
