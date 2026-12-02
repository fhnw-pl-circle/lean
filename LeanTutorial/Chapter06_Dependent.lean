/-
================================================================================
Chapter 6 — Dependent types in anger                            (⏱ ~10 min)
================================================================================

Dependent types let a *type* mention a *value*.  This is what lets you state
invariants that the type checker enforces for free: a length-indexed vector
cannot be built with the wrong length, so functions over it need no runtime
checks and no separate correctness proof.  This is the part of Lean that most FP
languages simply do not have.
-/

namespace Dependent

universe u

/- ---------------------------------------------------------------------------
  Length-indexed vectors: the invariant is in the type
--------------------------------------------------------------------------- -/

inductive Vec (α : Type u) : Nat → Type u where
  | nil  : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)
deriving Repr

namespace Vec

-- `append xs ys` is `xs ++ ys`.  The result index is written `n + m` (not
-- `m + n`) because `Nat.add` unfolds on its *second* argument, and dependent
-- pattern matching only sees *definitional* equalities.  `n + m` and `m + n`
-- are propositionally equal, but Lean wants the definitional form here.
def append : Vec α m → Vec α n → Vec α (n + m)
  | .nil,        ys => ys
  | .cons x xs,  ys => .cons x (append xs ys)

#eval append (.cons 1 (.cons 2 .nil)) (.cons 3 .nil)   -- [1, 2, 3]

-- Totality: a `head` is only defined for non-empty vectors.  We express that in
-- the *type* (`n + 1`) rather than with an `Option` or an exception.
def head : Vec α (n + 1) → α
  | .cons x _ => x

#eval head (.cons 9 .nil)

-- A `map` that provably preserves length — the return type says `Vec β n`.
def map (f : α → β) : Vec α n → Vec β n
  | .nil       => .nil
  | .cons x xs => .cons (f x) (map f xs)

#eval map (· + 1) (.cons 1 (.cons 2 .nil))

-- Safe indexing with `Fin n`, the type of naturals `< n`.  The bound proof is
-- threaded through the recursion; no run-time bounds check is possible.
def get : (v : Vec α n) → Fin n → α
  | .cons x _,  ⟨0, _⟩      => x
  | .cons _ xs, ⟨i + 1, h⟩  => xs.get ⟨i, by omega⟩

#eval get (.cons 10 (.cons 20 .nil)) 1

end Vec

-- `Fin n` is a subtype of `Nat` carrying a bound proof.
#check Fin
#check (2 : Fin 3)
-- The following would be a *compile-time* error: there is no inhabitant of
-- `Fin 3` at `3`, because that would require a proof of `3 < 3`.
--   def bad : Fin 3 := 3

/- ---------------------------------------------------------------------------
  Subtypes and sigma types
--------------------------------------------------------------------------- -/

-- `Subtype` (notation `{x // p x}`) pairs a value with a proof.  It lives in
-- `Type`, unlike `Exists`, which lives in `Prop` (proof-irrelevant).
def Positive : Type := { n : Nat // 0 < n }

theorem positive_add (a b : Positive) : 0 < a.1 + b.1 := by
  have ha : 0 < a.1 := a.2
  have hb : 0 < b.1 := b.2
  omega

-- `Sigma` (notation `Σ x, β x`) is the `Type`-valued dependent pair, where the
-- second component's *type* may depend on the first value.
def depPair : Σ n : Nat, Fin (n + 2) :=
  ⟨3, 4⟩

#check depPair.1    -- Nat
#check depPair.2    -- Fin (depPair.1 + 2)

/- ---------------------------------------------------------------------------
  Why this matters
--------------------------------------------------------------------------- -/

-- Contrast two ways to write a division function:

-- (a) partial: the caller must remember to check the divisor.
def div? (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)

-- (b) total: the *type* forbids a zero divisor, so there is no failure case.
def div (a : Nat) (b : { n : Nat // n ≠ 0 }) : Nat := a / b.1

-- The second version cannot be called with `0` and needs no `match` on the
-- result: the burden has moved from run time to the type checker.

end Dependent
