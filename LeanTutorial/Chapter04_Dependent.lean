/-
================================================================================
Chapter 4 — Dependent types                                      (⏱ ~12 min)
================================================================================

Dependent types let a *type* mention a *value*.  This is the feature most
functional languages lack.  It lets you put invariants directly into types, so
that functions which would otherwise be partial (and need `Option`, exceptions,
or runtime checks) become *total* and need no separate correctness proof.

We leave trees here and use the canonical example: a **length-indexed vector**.
-/

import LeanTutorial.Chapter03_Induction

namespace Chapter04

/- ---------------------------------------------------------------------------
  Vectors indexed by their length
--------------------------------------------------------------------------- -/

-- Read the type carefully: `Vec α : Nat → Type`.  `Vec` is indexed by a *number*,
-- and the constructors pin that number down: `nil` has length `0`, and `cons`
-- increases it by one.  It is impossible to build a `Vec α 3` with two elements.
inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)
deriving Repr

#check Vec          -- Type → Nat → Type
#check Vec.nil
#check Vec.cons

namespace Vec

-- `append xs ys` is `xs ++ ys`.  Notice that `nil` type-checks against
-- `Vec α (0 + n)` because `0 + n` is *not* definitionally `n`...  which is why
-- the result index below is written `n + m` rather than `m + n`: `Nat.add`
-- unfolds on its second argument, and dependent matching only sees
-- *definitional* equalities.  (The two are propositionally equal; Lean just
-- wants the definitional form here.)
def append : Vec α m → Vec α n → Vec α (n + m)
  | .nil,       ys => ys
  | .cons x xs, ys => .cons x (append xs ys)

#eval append (.cons 1 (.cons 2 .nil)) (.cons 3 .nil)   -- [1, 2, 3]

-- A `head` is only defined for *non-empty* vectors.  Instead of returning an
-- `Option`, we say so in the **type**: the input has length `n + 1`, which only
-- matches a `cons`.  The `nil` case cannot arise, so there is no branch for it.
def head : Vec α (n + 1) → α
  | .cons x _ => x

#eval head (.cons 9 .nil)

-- `map` preserves length — and the type system knows it: the result is
-- `Vec β n`, the same index as the input.
def map (f : α → β) : Vec α n → Vec β n
  | .nil       => .nil
  | .cons x xs => .cons (f x) (map f xs)

/- ---------------------------------------------------------------------------
  Safe indexing with `Fin`
--------------------------------------------------------------------------- -/

-- `Fin n` is the type of natural numbers *strictly below* `n`.  A value of
-- `Fin n` carries a proof of its bound, so it is impossible to build one that
-- is out of range.  `#check` shows it is a `Subtype`.
#check Fin
#check (2 : Fin 3)
-- The following would be a *compile-time* error (it would need `3 < 3`):
--   def bad : Fin 3 := 3

-- Indexing is total: we demand a `Fin n`, so no bounds check is needed.  The
-- bound proof is threaded through the recursion (`by omega`).
def get : (v : Vec α n) → Fin n → α
  | .cons x _,  ⟨0, _⟩     => x
  | .cons _ xs, ⟨i + 1, h⟩ => xs.get ⟨i, by omega⟩

#eval get (.cons 10 (.cons 20 .nil)) 1

end Vec

/- ---------------------------------------------------------------------------
  Subtypes: values bundled with a proof
--------------------------------------------------------------------------- -/

-- `{x // p x}` is `Subtype p`: a value together with a proof that it satisfies
-- `p`.  Unlike `Exists` (which lives in `Prop`), a `Subtype` lives in `Type`,
-- so the value is available for computation.
def Positive : Type := { n : Nat // 0 < n }

def two : Positive := ⟨2, by decide⟩

-- The proof travels with the value:
example (p : Positive) : 0 < p.1 := p.2

-- Contrast two ways to write division.  The first defers the check to run time;
-- the second moves it to the type checker, so it cannot be called with `0` and
-- has no failure case.
def div? (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)

def div (a : Nat) (b : { n : Nat // n ≠ 0 }) : Nat := a / b.1

/- ---------------------------------------------------------------------------
  Your turn
--------------------------------------------------------------------------- -/

set_option warn.sorry false

namespace Vec

/-- 4.1  `replicate n x` is a vector of `n` copies of `x`.  Note the result
    index `Vec α n` forces the recursion to be length-correct. -/
def replicate (n : Nat) (x : α) : Vec α n := sorry

-- Solution:
-- def replicate : (n : Nat) → α → Vec α n
--   | 0,     _ => .nil
--   | n + 1, x => .cons x (replicate n x)

/-- 4.2  `tail` drops the first element.  It is total because the type says the
    vector is non-empty. -/
def tail : Vec α (n + 1) → Vec α n := sorry

-- Solution:
-- def tail : Vec α (n + 1) → Vec α n
--   | .cons _ xs => xs

/-- 4.3  Sum the elements of a vector of naturals. -/
def sum : Vec Nat n → Nat := sorry

-- Solution:
-- def sum : Vec Nat n → Nat
--   | .nil       => 0
--   | .cons x xs => x + sum xs

end Vec

end Chapter04
