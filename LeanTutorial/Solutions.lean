/-
================================================================================
Solutions to the exercises
================================================================================

Every chapter has holes to fill; the answers are written out here (and, more
concretely, as commented-out definitions next to each hole in the chapters).
The solutions live in this `Solutions` namespace so they do not collide with
the `sorry`-filled versions in the chapters.

Check this file with:

    lake env lean LeanTutorial/Solutions.lean
-/

import LeanTutorial.Chapter04_Dependent
import LeanTutorial.Chapter05_Math

open Chapter03 Chapter04

namespace Solutions

/- ---------------------------------------------------------------------------
  Chapter 1
--------------------------------------------------------------------------- -/

namespace BST

def height : BST α → Nat
  | .leaf       => 0
  | .node l _ r => max (height l) (height r) + 1

def count (y : Nat) : BST Nat → Nat
  | .leaf       => 0
  | .node l x r => (if x = y then 1 else 0) + count y l + count y r

def mirror : BST α → BST α
  | .leaf       => .leaf
  | .node l x r => .node (mirror r) x (mirror l)

end BST

/- ---------------------------------------------------------------------------
  Chapter 2
--------------------------------------------------------------------------- -/

theorem or_comm (p q : Prop) : p ∨ q → q ∨ p
  | .inl hp => .inr hp
  | .inr hq => .inl hq

theorem not_and_self (p : Prop) : ¬(p ∧ ¬p) :=
  fun h => h.2 h.1

theorem size_node_def (l r : BST α) (x : α) :
    (BST.node l x r).size = l.size + r.size + 1 := rfl

theorem zero_mul' (n : Nat) : 0 * n = 0 := by omega

/- ---------------------------------------------------------------------------
  Chapter 3
--------------------------------------------------------------------------- -/

theorem toList_map (f : α → β) (t : BST α) : (t.map f).toList = t.toList.map f := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr =>
    simp [BST.map, BST.toList, ihl, ihr, List.map_append]

theorem size_le_size_insert (t : BST Nat) (x : Nat) :
    t.size ≤ (insert t x).size := by
  rcases size_insert t x with h | h <;> omega

/- ---------------------------------------------------------------------------
  Chapter 4
--------------------------------------------------------------------------- -/

namespace VecSol

def replicate : (n : Nat) → α → Vec α n
  | 0,     _ => .nil
  | n + 1, x => .cons x (replicate n x)

def tail : Vec α (n + 1) → Vec α n
  | .cons _ xs => xs

def sum : Vec Nat n → Nat
  | .nil       => 0
  | .cons x xs => x + sum xs

end VecSol

#eval VecSol.replicate 3 7
#eval VecSol.sum (.cons 1 (.cons 2 (.cons 3 .nil)))

/- ---------------------------------------------------------------------------
  Chapter 5
--------------------------------------------------------------------------- -/

open Finset
open scoped BigOperators

theorem sum_evens (n : Nat) : ∑ i ∈ range (n + 1), (2 * i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

example (x y : ℝ) : (x + y) ^ 2 - (x - y) ^ 2 = 4 * x * y := by ring

end Solutions

/- ---------------------------------------------------------------------------
  Sanity checks
--------------------------------------------------------------------------- -/

#eval Solutions.BST.height (BST.node (.node .leaf 1 .leaf) 2 .leaf)              -- 2
#eval Solutions.BST.count 1 (BST.node (.node .leaf 1 .leaf) 2 (.node .leaf 1 .leaf))  -- 2
#eval Solutions.VecSol.replicate 3 7                                            -- [7, 7, 7]
#eval Solutions.VecSol.sum (.cons 1 (.cons 2 (.cons 3 .nil)))                   -- 6
