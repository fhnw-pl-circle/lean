/-
================================================================================
Chapter 4 — Tactic mode and automation                           (⏱ ~10 min)
================================================================================

Term-mode proofs are programs.  That is beautiful and, for large developments,
unreadable.  Lean's other half is *tactic mode*: inside `by`, you write a script
that manipulates the goal and the local context.  Tactics are just
metaprograms (Chapter 7!) that build the term for you, and you can inspect the
result with `#print` — the output is an ordinary term-mode proof.

The feature that sets Lean apart from Coq/Agda here is the maturity of its
built-in *decision procedures*: `simp`, `omega`, `decide`, etc.  They turn many
routine goals into one-liners.  Even more (`ring`, `linarith`, `norm_num`,
`positivity`, `tauto`, `aesop`) come with the Mathlib library, which we are not
depending on in this project — see the README for how to add it.
-/

namespace Tactics

-- `intro`, `exact`, `apply` — the core of goal-directed proving.
theorem modus_ponens (p q : Prop) : (p → q) → p → q := by
  intro hpq hp
  exact hpq hp

-- `apply` works backwards: to prove the goal, find a lemma whose conclusion
-- matches, and the lemma's premises become new goals.
theorem chain (p q r : Prop) : (p → q) → (q → r) → p → r := by
  intro hpq hqr hp
  apply hqr
  exact hpq hp

-- `constructor` splits a goal along its (inductive) constructor; `cases`
-- destructures a hypothesis.
example (p q : Prop) (h : p ∧ q) : q ∧ p := by
  cases h with
  | intro hp hq => exact ⟨hq, hp⟩

-- `⟨..., ...⟩` and `constructor` are the same idea at different levels.
example (p q : Prop) : p → q → p ∧ q := by
  intro hp hq
  exact ⟨hp, hq⟩

-- `have` introduces intermediate facts; `obtain`/`rcases` destructures.
example (p q : Prop) (h : p ∧ (p → q)) : q := by
  obtain ⟨hp, hpq⟩ := h
  exact hpq hp

-- `rw` rewrites with an equation; `<;>` applies a tactic to all goals.
example (p q r : Prop) (h : p ↔ q) : p ∧ r ↔ q ∧ r := by
  rw [h]

/- ---------------------------------------------------------------------------
  `simp`: the simplifier (a confluent rewriter with a huge, extensible set)
--------------------------------------------------------------------------- -/

-- `simp` normalises with `@[simp]` lemmas until no rule applies.
example (xs : List Nat) : [] ++ xs = xs := by simp

example (n : Nat) : n + 0 = n := by simp

example (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by
  simp [List.length_append]

-- `simp?` reports which lemmas fired; `simpa` simplifies the goal and then
-- closes it with the supplied proof.
example (xs : List Nat) : xs ++ [] = xs := by simp

example (a b : Nat) (h : a + b = 5) : b + a = 5 := by
  simpa [Nat.add_comm] using h

/- ---------------------------------------------------------------------------
  Decision procedures available in core: `omega`, `decide`, `contradiction`
--------------------------------------------------------------------------- -/

-- `omega` decides linear arithmetic over `Nat`/`Int` (Presburger), including
-- hypotheses like `≤`, `<`, disequalities and integer division by constants.
example (a b c : Nat) (h : a + b ≤ c) : a ≤ c := by omega

-- `decide` evaluates a *closed*, decidable proposition in the kernel.
example : 13 * 17 = 221 := by decide
example : (List.range 5).length = 5 := by decide

-- For a *free* variable, case-split first and let `decide`/`rfl` finish.
example (b : Bool) : b || !b = true := by cases b <;> rfl

-- `contradiction` closes any goal from an explicit inconsistency in context.
example (p : Prop) (hp : p) (hnp : ¬p) : 42 = 7 := by contradiction

/- ---------------------------------------------------------------------------
  A tactic proof is still just a term
--------------------------------------------------------------------------- -/

theorem tactic_or_comm (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

-- Uncomment to see the term the tactics produced (it is exactly the
-- term-mode proof from Chapter 3):
-- #print tactic_or_comm

end Tactics
