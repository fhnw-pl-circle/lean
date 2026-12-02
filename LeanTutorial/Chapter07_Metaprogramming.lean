/-
================================================================================
Chapter 7 — Metaprogramming: Lean is extensible                  (⏱ ~8 min)
================================================================================

Lean is written in Lean.  The parser, the elaborator, the tactics, and the
`deriving` mechanism are ordinary Lean code, and you can hook into all of them.
Even `#check`, `#eval`, and `simp` are metaprograms.  This chapter only gives a
taste; the point is that *syntax is programmable*, which is why user libraries
(Mathlib in particular) can introduce convenient notation and automation.

`import Lean` gives us access to the compiler's own API (the `Lean` namespace).
-/

import Lean

open Lean Elab Command Term Tactic

namespace Meta

/- ---------------------------------------------------------------------------
  1. Term macros: new notation that expands to existing terms
--------------------------------------------------------------------------- -/

-- Square any term by expanding to multiplication.  `t:term` is a parsed
-- sub-term; the backtick-quoted `` `(...) `` builds syntax with holes.
macro "square " t:term : term => `($t * $t)

#eval square 7
#check fun (n : Nat) => square n

-- Macros can pattern-match on their arguments via `macro_rules`.
syntax "ifzero " term " then " term " else " term : term
macro_rules
  | `(ifzero $c then $t else $e) => `(if $c = 0 then $t else $e)

#eval ifzero 0 then 1 else 2
#eval ifzero 5 then 1 else 2

-- Custom infix notation is just as easy.
notation a " ⧺ " b => a ++ b
#eval [1, 2] ⧺ [3, 4]

/- ---------------------------------------------------------------------------
  2. Command macros: new commands
--------------------------------------------------------------------------- -/

-- A command that behaves like `#eval`.
syntax "myeval " term : command
macro_rules
  | `(myeval $t) => `(#eval $t)

myeval 6 * 7

/- ---------------------------------------------------------------------------
  3. Tactics are metaprograms too
--------------------------------------------------------------------------- -/

-- A tactic that logs a message and then runs an existing tactic.
elab "say " s:str : tactic => logInfo s.getString

example : 1 + 1 = 2 := by
  say "hello from a custom tactic"
  decide

-- The real power move: inspect the goal from inside a tactic.
elab "show_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  logInfo m!"current goal: {t}"

example : ∀ n : Nat, n + 0 = n := by
  show_goal
  intro n
  simp

/- ---------------------------------------------------------------------------
  4. `deriving` is codegen you can extend
--------------------------------------------------------------------------- -/

structure Config where
  name : String
  retries : Nat
deriving Repr, BEq, Inhabited

#eval (default : Config)
#eval ({ name := "db", retries := 3 } : Config) == { name := "db", retries := 3 }

end Meta
