/-
================================================================================
Chapter 3 — Induction and correctness                             (⏱ ~12 min)
================================================================================

Every `inductive` type comes with an **induction principle**.  `induction` in
tactic mode and structural recursion in a `def` are the same principle viewed
from two directions.  Now we use it to prove facts about the tree, and then to
prove the key law of a binary search tree's `insert`.
-/

import LeanTutorial.Chapter02_Proofs

namespace Chapter03

open BST

/- ---------------------------------------------------------------------------
  Induction on the tree
--------------------------------------------------------------------------- -/

-- `induction t with` produces one goal per constructor.  Case tags are named
-- after the constructors (`leaf`, `node`).  For recursive arguments, Lean hands
-- you the *induction hypothesis* for each: here `ihl` for the left subtree and
-- `ihr` for the right.
theorem size_map (f : α → β) (t : BST α) : (t.map f).size = t.size := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr =>
    -- `simp [...]` unfolds the definitions and uses the two hypotheses.
    simp [BST.map, BST.size, ihl, ihr]

-- A slightly bigger structural fact.  `omega` finishes the arithmetic that
-- `simp` leaves behind.
theorem length_toList (t : BST α) : t.toList.length = t.size := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr =>
    simp only [BST.toList, BST.size, ihl, ihr, List.length_append,
      List.length_cons, List.length_nil]
    omega

/- ---------------------------------------------------------------------------
  An ordered binary search tree
--------------------------------------------------------------------------- -/

-- For the ordered operations we work concretely with `BST Nat` and `<`, which
-- keeps the proofs tractable.  `member` returns a `Bool`: it walks left/right
-- according to the comparison at each node.
def member : BST Nat → Nat → Bool
  | .leaf, _ => false
  | .node l x r, y =>
    if y < x then member l y
    else if x < y then member r y
    else true

-- `insert` walks down the same way, adding a new leaf (or doing nothing if the
-- value is already present).
def insert : BST Nat → Nat → BST Nat
  | .leaf, x => .node .leaf x .leaf
  | .node l y r, x =>
    if x < y then .node (insert l x) y r
    else if y < x then .node l y (insert r x)
    else .node l y r

/- ---------------------------------------------------------------------------
  Correctness of `insert`
--------------------------------------------------------------------------- -/

-- The inserted value is always found afterwards.  The proof is induction on the
-- tree plus a case split on the comparisons; note that `insert` and `member`
-- take the *same* branch for the *same* key, which is the crux.
-- `rw [ite_eq_left h]` reduces `if c then a else b` to `a` given a proof of `c`.
theorem member_insert_self (t : BST Nat) (x : Nat) :
    member (insert t x) x = true := by
  induction t with
  | leaf => simp [insert, member]
  | node l y r ihl ihr =>
    simp only [insert]
    by_cases h1 : x < y
    · rw [ite_eq_left h1]
      simp only [member, ite_eq_left h1]
      exact ihl
    · rw [ite_eq_right h1]
      by_cases h2 : y < x
      · rw [ite_eq_left h2]
        simp only [member, ite_eq_right h1, ite_eq_left h2]
        exact ihr
      · rw [ite_eq_right h2]
        simp only [member, ite_eq_right h1, ite_eq_right h2]

-- Inserting grows the tree by at most one node.  The result is a *disjunction*:
-- either the value was already there (size unchanged) or it was added.
theorem size_insert (t : BST Nat) (x : Nat) :
    (insert t x).size = t.size ∨ (insert t x).size = t.size + 1 := by
  induction t with
  | leaf => right; simp [insert, BST.size]
  | node l y r ihl ihr =>
    simp only [insert]
    split
    · rename_i h
      rcases ihl with h' | h'
      · left;  simp only [BST.size, h']
      · right; simp only [BST.size, h']; omega
    · rename_i h1
      split
      · rename_i h2
        rcases ihr with h' | h'
        · left;  simp only [BST.size, h']
        · right; simp only [BST.size, h']; omega
      · left; simp only [BST.size]

/- ---------------------------------------------------------------------------
  Your turn
--------------------------------------------------------------------------- -/

set_option warn.sorry false

-- 3.1  `map` commutes with the inorder traversal.  You will want
--      `List.map_append`.  (`BST.map` and `BST.toList` are the names of the
--      definitions from Chapter 1.)
theorem toList_map (f : α → β) (t : BST α) : (t.map f).toList = t.toList.map f := sorry

-- Solution:
-- theorem toList_map (f : α → β) (t : BST α) : (t.map f).toList = t.toList.map f := by
--   induction t with
--   | leaf => rfl
--   | node l x r ihl ihr =>
--     simp [BST.map, BST.toList, ihl, ihr, List.map_append]

-- 3.2  `insert` never shrinks the tree.  Derive this from `size_insert`.
theorem size_le_size_insert (t : BST Nat) (x : Nat) : t.size ≤ (insert t x).size := sorry

-- Solution:
-- theorem size_le_size_insert (t : BST Nat) (x : Nat) : t.size ≤ (insert t x).size := by
--   rcases size_insert t x with h | h <;> omega

end Chapter03
