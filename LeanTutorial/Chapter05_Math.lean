/-
================================================================================
Chapter 5 — A look at the mathematics
================================================================================

Everything so far used only Lean's core.
But Lean is also used by mathematicians as a proof assistant with **Mathlib**.
This chapter is a small taste of it and shows how short simple proofs get.

Mathlib is a dependency, so this file starts with `import Mathlib`.
-/

import Mathlib

namespace Chapter05

open Finset
open scoped BigOperators

/- ---------------------------------------------------------------------------
  `ring`: identities in any commutative (semi)ring
--------------------------------------------------------------------------- -/

-- `ring` proves equalities that hold in every commutative ring, by normalizing
-- both sides to a canonical polynomial form.
example (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

example (a b : ℤ) : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring

/- ---------------------------------------------------------------------------
  `norm_num`, `positivity`, `linarith`: arithmetic and inequalities
--------------------------------------------------------------------------- -/

-- `norm_num` evaluates concrete numeric expressions exactly.
example : (12 : ℚ) / 8 = 3 / 2 := by norm_num

-- `positivity` proves that expressions built from positive pieces are positive.
example (n : Nat) : 0 < n ^ 2 + 1 := by positivity

-- `linarith` proves linear inequalities from linear hypotheses.
example (a b : ℝ) (h : a ≤ b) : a ≤ (a + b) / 2 := by linarith

/- ---------------------------------------------------------------------------
  A real theorem, by induction
--------------------------------------------------------------------------- -/

-- The sum of the first `n` odd numbers is `n²`.
-- `∑ i in range n, ...` is Mathlib's big-operator notation, and
-- `sum_range_succ` describes how a sum over `range (n + 1)` relates to one
-- over `range n`.
-- The induction is the same `induction ... with` from chapter 3.
theorem sum_odds (n : Nat) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

#eval ∑ i ∈ range 5, (2 * i + 1)   -- 25

/- ---------------------------------------------------------------------------
  Your turn
--------------------------------------------------------------------------- -/

set_option warn.sorry false

-- 5.1  The sum of the first `n + 1` even numbers is `n * (n + 1)`.
--      Induct on `n`, `rw [sum_range_succ, ih]`, then `ring`.
theorem sum_evens (n : Nat) : ∑ i ∈ range (n + 1), (2 * i) = n * (n + 1) := sorry

-- 5.2  A polynomial identity over the reals, by `ring`.
example (x y : ℝ) : (x + y) ^ 2 - (x - y) ^ 2 = 4 * x * y := sorry

end Chapter05
