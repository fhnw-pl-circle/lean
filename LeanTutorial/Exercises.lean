/-
================================================================================
Exercises
================================================================================

Replace each `sorry` with a proof or definition.  `sorry` is Lean's "admit": it
type-checks but prints a warning, so you can fill the holes one at a time and
watch the warnings disappear.

Check your work with:

    lake env lean LeanTutorial/Exercises.lean

and compare against `Solutions.lean`.
-/

namespace Exercises

/- ---------------------------------------------------------------------------
  1. Induction over a list.  Define `sum`, then prove it distributes over `++`.
--------------------------------------------------------------------------- -/

def sum : List Nat → Nat :=
  sorry

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys :=
  sorry

/- ---------------------------------------------------------------------------
  2. A propositional tautology, in term mode (no tactics needed).
--------------------------------------------------------------------------- -/

theorem not_and_not (p : Prop) : ¬(p ∧ ¬p) :=
  sorry

/- ---------------------------------------------------------------------------
  3. Reversal is an involution.
     Hints: `List.reverse_cons`, `List.reverse_append`.
--------------------------------------------------------------------------- -/

theorem reverse_reverse (xs : List α) : xs.reverse.reverse = xs :=
  sorry

/- ---------------------------------------------------------------------------
  4. A length-indexed `replicate`: the length is guaranteed by the type.
--------------------------------------------------------------------------- -/

inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

namespace Vec

def replicate : (n : Nat) → α → Vec α n :=
  sorry

end Vec

/- ---------------------------------------------------------------------------
  5. Write a macro so that `double t` means `t + t`.  (Uncomment and complete.)
--------------------------------------------------------------------------- -/

-- macro "double " t:term : term => sorry
-- #eval double 21   -- should print 42

end Exercises
