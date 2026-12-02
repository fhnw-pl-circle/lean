/-
================================================================================
Chapter 3 — Propositions as types (Curry–Howard)                 (⏱ ~10 min)
================================================================================

This is the single most important idea in Lean.  A proposition is a *type*, and
a proof of it is a *term* of that type.  Logical connectives aren't built into
the language — they are ordinary inductive definitions, and "proof by cases",
"modus ponens", etc. are just pattern matching and function application.

Because `Prop` is a universe of *proof-irrelevant* types, the compiler knows two
proofs of the same proposition are interchangeable.  This is why proofs can be
erased at run time and why you never branch on the *shape* of a proof in a way
that changes computed data.
-/

namespace Propositions

-- The connectives are all in the standard prelude.
#check True
#check False
#check And
#check Or
#check Not
#check Iff
#check Exists

-- Look at how they are defined.  `And p q` has one constructor taking `p` and
-- `q`; `Or p q` has two; `Not p` is *defined* as `p → False`.
#print And
#print Or
#print Not

/- ---------------------------------------------------------------------------
  Conjunction, disjunction, negation — in term mode
--------------------------------------------------------------------------- -/

-- `⟨a, b⟩` is the anonymous constructor, `x.1`/`x.2` are projections.
theorem and_comm (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.2, h.1⟩

-- Pattern matching in a lambda destructures the pair.
theorem and_assoc (p q r : Prop) : (p ∧ q) ∧ r → p ∧ q ∧ r :=
  fun ⟨⟨hp, hq⟩, hr⟩ => ⟨hp, hq, hr⟩

-- `Or.elim` is ordinary case analysis on the two constructors.
theorem or_comm (p q : Prop) : p ∨ q → q ∨ p
  | .inl hp => .inr hp
  | .inr hq => .inl hq

-- `Not p` unfolds to `p → False`; `False.elim` is the recursor for `False`
-- (ex falso quodlibet).
theorem contrapositive (p q : Prop) : (p → q) → ¬q → ¬p :=
  fun hpq hnq hp => hnq (hpq hp)

theorem explosion (p : Prop) : False → p := False.elim

-- Iff is a structure with two implications; `Iff.mp`/`Iff.mpr`/`.1`/`.2`.
theorem not_not_intro (p : Prop) : p -> ¬¬p :=
  fun hp hn => hn hp

/- ---------------------------------------------------------------------------
  Equality is an inductive type; `rfl` is its only constructor
--------------------------------------------------------------------------- -/

#print Eq

-- Definitional (a.k.a. computational) equality: both sides *reduce* to the
-- same term, so `rfl` works.  `n + 0` reduces to `n` because `Nat.add` recurses
-- on its second argument.
example (n : Nat) : n + 0 = n := rfl

-- `Eq.subst` / rewriting: if `a = b`, anything true of `a` is true of `b`.
theorem eq_comm_example (a b : Nat) (h : a = b) : b = a := h.symm

theorem congr_example (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b :=
  congrArg f h

/- ---------------------------------------------------------------------------
  Quantifiers: `∀` is the dependent function type, `∃` is an inductive type
--------------------------------------------------------------------------- -/

-- `∀ x, P x` is notation for a dependent function type `(x : α) → P x`.
example (α : Type) (P : α → Prop) (h : ∀ x, P x) (a : α) : P a := h a

-- A proof of `∃ n, n > 3` is a witness together with a proof about it.
theorem exists_example : ∃ n : Nat, n > 3 :=
  ⟨4, by decide⟩

-- Using an existential means destructuring the pair.
theorem exists_use : (∃ n : Nat, n > 3) → ∃ m : Nat, m > 2 :=
  fun ⟨n, hn⟩ => ⟨n, by omega⟩

/- ---------------------------------------------------------------------------
  Defining your own connective: it is *just* an inductive type
--------------------------------------------------------------------------- -/

/-- A hand-rolled conjunction. -/
inductive MyAnd (p q : Prop) : Prop where
  | intro : p → q → MyAnd p q

theorem myAnd_comm (p q : Prop) : MyAnd p q → MyAnd q p :=
  fun ⟨hp, hq⟩ => ⟨hq, hp⟩

/- ---------------------------------------------------------------------------
  Proof irrelevance
--------------------------------------------------------------------------- -/

-- Any two proofs of the same proposition are equal.  Propositions are
-- subsingletons.
theorem proofs_are_equal (p : Prop) (h₁ h₂ : p) : h₁ = h₂ :=
  Subsingleton.elim h₁ h₂

end Propositions
