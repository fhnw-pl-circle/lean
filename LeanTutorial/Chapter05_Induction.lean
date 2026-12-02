/-
================================================================================
Chapter 5 — Induction and recursion, two views of one thing       (⏱ ~8 min)
================================================================================

Every inductive type comes with an induction principle.  `induction` in tactic
mode and structural recursion in term/`def` mode are the same principle viewed
from two directions.  `import` pulls in the `Tree` type from Chapter 2 so we can
prove things about real data.
-/

import LeanTutorial.Chapter02_Data

namespace Induction

open Tree

/- ---------------------------------------------------------------------------
  Induction over `Nat` is just recursion on the induction principle
--------------------------------------------------------------------------- -/

theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

-- `Nat.add` recurses on its second argument, so associativity is proved by
-- induction on that argument, rewriting with the induction hypothesis.
theorem add_assoc (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.add_succ, Nat.add_succ, Nat.add_succ, ih]

/- ---------------------------------------------------------------------------
  Generalizing the induction hypothesis
--------------------------------------------------------------------------- -/

/-- Reversing with an accumulator. -/
def revAux : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revAux xs (x :: acc)

-- The naive statement `revAux xs [] = xs.reverse` is not general enough: the
-- accumulator must stay universally quantified, so we say `generalizing ys`.
theorem revAux_eq (xs ys : List α) : revAux xs ys = xs.reverse ++ ys := by
  induction xs generalizing ys with
  | nil => simp [revAux]
  | cons x xs ih => simp [revAux, ih, List.reverse_cons, List.append_assoc]

/- ---------------------------------------------------------------------------
  Induction on a user-defined type
--------------------------------------------------------------------------- -/

-- `map` preserves the size of a tree.  The induction hypothesis is available
-- once per recursive argument (`ihl`, `ihr`).
theorem size_map (f : α → β) (t : Tree α) : (t.map f).size = t.size := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr => simp [Tree.map, Tree.size, ihl, ihr]

/- ---------------------------------------------------------------------------
  Strong (well-founded) induction
--------------------------------------------------------------------------- -/

-- Ordinary `induction` on `Nat` gives you the hypothesis only for the immediate
-- predecessor.  Strong induction gives it for *all* smaller values.  This is
-- what justifies recursively-defined functions and is always available via
-- `Nat.strongRecOn` (and, for arbitrary types, well-founded recursion).
theorem parity (n : Nat) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨0, Or.inl rfl⟩
    | m + 1 =>
      obtain ⟨k, hk | hk⟩ := ih m (Nat.lt_succ_self m)
      · exact ⟨k, Or.inr (by omega)⟩
      · exact ⟨k + 1, Or.inl (by omega)⟩

end Induction
