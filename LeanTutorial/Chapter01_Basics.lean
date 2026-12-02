/-
================================================================================
Chapter 1 — The functional core, and one language for two jobs   (⏱ ~8 min)
================================================================================

Lean is a *dependently typed, purely functional* programming language and an
interactive theorem prover in one system.  If you already know a functional
language (Haskell, OCaml, F#, ...) the surface syntax will feel familiar.  The
part that is genuinely different is that the same language, the same type
checker, and even the same functions are used for *programs* and for *proofs*.

This chapter covers the ordinary programming side, and points out the handful
of places where Lean deliberately does NOT behave like Haskell.
-/

-- `#eval` runs code at compile time and prints the result.  The result is a
-- compile-time *diagnostic*, not a run-time `print`.
#eval 2 + 2
#eval String.length "hello, Lean"

-- `#check` prints the type of an expression; `#print` shows its definition.
#check "Hello"
#check 5
#check Nat
#check Nat.add
#print Nat.add

-- Definitions are ordinary.  `Nat` is arbitrary-precision, so this is exact.
def factorial : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * factorial n

#eval factorial 10
#eval factorial 30          -- no overflow, no bignum library needed

-- Lean is *total* by default: every function must terminate.  `factorial`
-- above is accepted by the *structural recursion* checker because the
-- recursive call is syntactically on a smaller argument.

namespace Basics

-- Functions are curried and higher-order, exactly as you expect.
def plus (a b : Nat) : Nat := a + b

#check plus        -- Nat → Nat → Nat
#check plus 1      -- Nat → Nat  (partial application)

-- Section variables / implicit arguments.  Braces `{...}` mean the argument is
-- usually inferred from the expected type.
def identity {α : Type} (x : α) : α := x
#eval identity 42
#eval identity "works for any type"

-- `Type` is itself a term!  `Nat : Type`, and `Type : Type 1`, and so on.
-- There is an infinite tower of universes.  This is what lets you quantify over
-- types (`{α : Type}`) while keeping the logic consistent.
#check Nat
#check Type
#check Type 1

-- Local definitions with `let`, and Lean's string interpolation.
def greet (name : String) : String :=
  let greeting := "Hello"
  s!"{greeting}, {name}!"

#eval greet "functional programmer"

end Basics

/- ---------------------------------------------------------------------------
  Records / structures and `deriving`
--------------------------------------------------------------------------- -/

-- A structure is a record.  `deriving Repr` asks Lean to *generate* a printer,
-- so `#eval` can display values.  `deriving` is a form of metaprogramming you
-- will meet again in Chapter 7.
structure Point where
  x : Float
  y : Float
deriving Repr, BEq

def origin : Point := { x := 0.0, y := 0.0 }

def Point.add (p q : Point) : Point :=
  { x := p.x + q.x, y := p.y + q.y }

#eval origin
#eval origin.add { x := 1.0, y := 2.5 }
#eval origin == origin

-- Functional update syntax: copy and override fields.
#eval { origin with y := 3.0 }

/- ---------------------------------------------------------------------------
  Type classes — ad-hoc polymorphism done with the same machinery as proofs
--------------------------------------------------------------------------- -/

-- A type class is just a structure whose fields are operations, plus a database
-- of *instances* that the elaborator searches automatically.  Haskell's
-- type classes are the direct analogue.
class Pretty (α : Type) where
  pretty : α → String

instance : Pretty Nat where
  pretty n := s!"nat({n})"

instance : Pretty Bool where
  pretty b := if b then "yes" else "no"

def showPretty {α : Type} [Pretty α] (x : α) : String := Pretty.pretty x

#eval showPretty 7
#eval showPretty true

-- You can ask the elaborator which instance it would pick:
#synth Pretty Nat

/- ---------------------------------------------------------------------------
  Interlude: the same file, two modes
--------------------------------------------------------------------------- -/

-- Inside a `def` you write *terms*.  Inside a `by` block you write *tactics*.
-- Both produce a term; tactics are just a script for building it interactively.
-- We will not prove anything here yet, but the bridge is worth seeing early:
example : 2 + 2 = 4 := by decide      -- a tactic proof of an equation
example : 2 + 2 = 4 := rfl            -- the same proof as a plain term
