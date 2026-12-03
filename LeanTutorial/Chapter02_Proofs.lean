/-
================================================================================
Chapter 2 — Propositions, equality, and proofs
================================================================================

This is the heart of Lean.
A **proposition is a type**, and a **proof is a term of that type** (the Curry–Howard correspondence).
Logical connectives are not built into the language; they are ordinary inductive definitions, so "proof by
cases" and "modus ponens" are just pattern matching and function application.
The same type checker that rejected a malformed `BST` will accept or reject your proofs.
-/

import LeanTutorial.Chapter01_Data

namespace Chapter02

/- ---------------------------------------------------------------------------
  `Prop` versus `Type`
--------------------------------------------------------------------------- -/

-- `Prop` is the type of **statements**.
-- A term of type `P : Prop` is a **proof** of `P`.
-- `Type` is the type of data. They are different universes.
-- The type of `Type` is `Type 1`, again a different universe.
-- There is an infinite hierarchy of universes.
#check True        -- True : Prop
#check (1 = 1)     -- 1 = 1 : Prop
#check Nat         -- Nat : Type
#check Prop        -- Prop : Type
#check Type        -- Type : Type 1
#check Type 1      -- Type 1 : Type 2

/- ---------------------------------------------------------------------------
  The connectives are ordinary definitions
--------------------------------------------------------------------------- -/

-- Read these definitions rather than memorizing them.
-- `And` has one constructor taking both proofs.
-- `Or` has two.
-- `Not p` is *defined* as `p → False`.
-- `False` has no constructors.
-- `Eq` has exactly one constructor, `rfl`.
#print And    -- ~Pair
#print Or     -- ~Either
#print Not
#print False  -- impossible
#print Eq

-- A proof of an implication `p → q` is literally a function from proofs of `p`
-- to proofs of `q`.
-- `⟨a, b⟩` is the anonymous constructor for `And`, and
-- `h.1` / `h.2` are its projections.
theorem and_comm (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.2, h.1⟩

-- `¬¬p` is `(p → False) → False`: a function that turns "p is refutable" into a
-- contradiction.
theorem not_not_intro (p : Prop) : p → ¬¬p :=
  fun hp hn => hn hp

/- ---------------------------------------------------------------------------
  Definitional equality: `rfl`
--------------------------------------------------------------------------- -/

-- `size` of a node is *by definition* the sum of the children's sizes plus one.
-- Lean computes this without any proof at all, so `rfl` (reflexivity) closes it.
example (l r : BST α) (x : α) :
    (BST.node l x r).size = l.size + r.size + 1 := rfl

-- Same story for `toList`: unfolding the definition gives exactly the stated
-- list.  This is *definitional* (or *computational*) equality.
example (l r : BST α) (x : α) :
    (BST.node l x r).toList = l.toList ++ [x] ++ r.toList := rfl

/- ---------------------------------------------------------------------------
  Propositional equality: when `rfl` is not enough
--------------------------------------------------------------------------- -/

-- `Nat.add` recurses on its *second* argument, so `n + 0` reduces to `n` and
-- `rfl` applies:
example (n : Nat) : n + 0 = n := rfl

-- But `0 + n` does *not* reduce to `n` (the recursion is stuck on the variable
-- `n`).  The two are equal, just not *definitionally* so — we need a proof.
-- `omega` is Lean's decision procedure for linear arithmetic, which is overkill here.
example (n : Nat) : 0 + n = n := by omega

-- This distinction between *definitional* and *propositional* equality is central.
-- `rfl` only ever proves the definitional kind.

/- ---------------------------------------------------------------------------
  Tactic mode
--------------------------------------------------------------------------- -/

-- Inside `by`, you script the proof instead of writing the term.
-- A tactic script is a program that *builds* a proof term;
-- the result is the same object.
-- `intro` introduces a hypothesis, i.e. gives a name to the assumptions/parameters.
theorem modus_ponens (p q : Prop) : (p → q) → p → q := by
  intro hpq hp
  exact hpq hp

-- `apply` works backwards: to prove the goal, use a lemma whose conclusion
-- matches, turning its premises into new goals.
theorem chain (p q r : Prop) : (p → q) → (q → r) → p → r := by
  intro hpq hqr hp
  apply hqr
  exact hpq hp

-- `rw` rewrites with a known equation; `simp` normalizes using lemmas tagged `@[simp]`.
-- Here `simp` knows `xs ++ [] = xs`.
example (xs : List Nat) : (xs ++ []).length = xs.length := by simp

-- `contradiction` closes any goal once the context contains `p` and `¬p`.
example (p q : Prop) (hp : p) (hnp : ¬p) : q := by contradiction

-- `rw` rewrites the goal using an equation.  If `a = b`, then `a + 1 = b + 1`.
example (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  rw [h]

/- ---------------------------------------------------------------------------
  Your turn
--------------------------------------------------------------------------- -/

set_option warn.sorry false

-- 2.1  Disjunction is commutative.  Pattern-match on the proof:
--      `| .inl hp => ...` and `| .inr hq => ...`.
theorem or_comm (p q : Prop) : p ∨ q → q ∨ p := sorry

-- 2.2  A proposition cannot be both true and false.
theorem not_and_self (p : Prop) : ¬(p ∧ ¬p) := sorry

-- 2.3  This one needs no tactic at all — it is *definitional*.
example (l r : BST α) (x : α) :
    (BST.node l x r).size = l.size + r.size + 1 := sorry

-- 2.4  Prove this with a tactic (`by ..`) (it is *not* `rfl`).
example (n : Nat) : 0 * n = 0 := sorry

end Chapter02
