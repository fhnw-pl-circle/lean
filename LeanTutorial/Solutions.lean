/-
================================================================================
Exercise solutions
================================================================================

    lake env lean LeanTutorial/Solutions.lean
-/

namespace Exercises

/- 1. ----------------------------------------------------------------------- -/

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    simp [sum, ih]
    omega

/- 2. ----------------------------------------------------------------------- -/

theorem not_and_not (p : Prop) : ¬(p ∧ ¬p) := by
  intro h
  exact h.2 h.1

/- 3. ----------------------------------------------------------------------- -/

theorem reverse_reverse (xs : List α) : xs.reverse.reverse = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.reverse_append]
    simp [ih]

/- 4. ----------------------------------------------------------------------- -/

inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

namespace Vec

def replicate : (n : Nat) → α → Vec α n
  | 0, _ => .nil
  | n + 1, x => .cons x (replicate n x)

end Vec

/- 5. ----------------------------------------------------------------------- -/

macro "double " t:term : term => `($t + $t)

#eval double 21

-- A couple of sanity checks for the earlier exercises:
#eval sum [1, 2, 3, 4]                         -- 10
#eval Vec.replicate 3 "x"                       -- ["x", "x", "x"]

end Exercises
