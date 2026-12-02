# Lean 4 in an Hour

A guided tour of Lean 4 for computer scientists who already know a functional
language (Haskell, OCaml, F#, Scala, ...). It is not a general programming
tutorial: it assumes you know recursion, algebraic data types, polymorphism,
higher-order functions, type classes, and monads. The focus is on the things
that make Lean *different* — features that are hard or impossible to find in
mainstream FP.

The tour is deliberately **thin and deep**. Rather than tick off every feature,
it follows a single grounded example — a binary search tree — from defining the
data (Chapter 1), through proofs about it (Chapters 2–3), then switches to a
length-indexed vector for dependent types (Chapter 4), and finishes with a small,
honest look at real mathematics in **Mathlib** (Chapter 5). Every new keyword is
explained when it appears: what it means, a tiny example, and why it exists.

Everything here is runnable and verified against **Lean 4.34.1** (see
`lean-toolchain`).

---

## Setup

The repository is already a Lake project. You need `elan` (the Lean toolchain
manager); the pinned version installs itself on first use.

```bash
# one-time: install elan if you don't have it
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y

# from the Lean-Tutorial/ directory:
lake build               # type-check Chapters 1–4 and build the demo exe
lake exe lean-tutorial   # run the compiled demo program
```

Chapters 1–4 use only Lean's **core**, so `lake build` stays fast and pulls in no
dependencies. Chapter 5 imports **Mathlib**; it is not part of the default build
target and is run directly:

```bash
lake env lean LeanTutorial/Chapter05_Math.lean
```

(The first time, Lake will fetch Mathlib and its precompiled cache — a one-off
download.)

For the best experience, open the folder in VS Code with the official **Lean 4**
extension. Then:

* Hover any term to see its type; click a lemma to jump to its definition.
* Put the cursor inside a `by` block and use the **InfoView** to see the current
  *goal* and *hypotheses*. This interactive feedback loop is how proofs are
  actually written — this tutorial's files are meant to be poked at, not just
  read.

Handy commands you will see everywhere: `#check e` (type of `e`), `#eval e`
(evaluate `e`), `#print f` (definition of `f`), `#synth C` (find a type-class
instance).

---

## Roadmap (~60 minutes)

| Time | Chapter | File |
|------|---------|------|
| 10 min | 1. Data and totality | `LeanTutorial/Chapter01_Data.lean` |
| 12 min | 2. Propositions, equality, and proofs | `LeanTutorial/Chapter02_Proofs.lean` |
| 12 min | 3. Induction and correctness | `LeanTutorial/Chapter03_Induction.lean` |
| 12 min | 4. Dependent types | `LeanTutorial/Chapter04_Dependent.lean` |
| 12 min | 5. A look at the mathematics (Mathlib) | `LeanTutorial/Chapter05_Math.lean` |

Each chapter ends with small exercises that build on the running example; the
answers are in `LeanTutorial/Solutions.lean` (and commented out beside each
hole so you can peek one at a time).

Read a chapter, then run it:

```bash
lake env lean LeanTutorial/Chapter01_Data.lean
```

`lake env lean <file>` checks one file and prints all `#eval`/`#check` output.

---

## Chapter 1 — Data and totality

**File:** `LeanTutorial/Chapter01_Data.lean`

We define the running example, a polymorphic binary search tree `BST α`, and the
usual structural functions over it: `size`, `toList`, `map`.

Two Lean-specific lessons:

* `inductive` is the *only* way to introduce data. From your constructors Lean
  derives a **recursion/induction principle** — the very same object you will use
  to prove things about the data in Chapter 3. Data and proofs are not separate
  features.
* Lean is **total by default**: every function must be shown to terminate. That
  is the biggest everyday difference from Haskell. `size` is accepted for free
  (structural recursion); the ordered `merge` is not, and needs a termination
  measure (`termination_by ... => size t1 + size t2`, discharged by `omega`).
  `partial def` opts out — at the cost of never being able to prove anything
  about the function again.

You also meet `namespace`/dot-notation, `deriving Repr`, and the difference
between a `def` (which computes) and a theorem (which does not).

## Chapter 2 — Propositions, equality, and proofs

**File:** `LeanTutorial/Chapter02_Proofs.lean`

The heart of Lean: **a proposition is a type, and a proof is a term of that
type** (Curry–Howard). The connectives are not built in — they are ordinary
inductive definitions, so `#print And`, `#print Or`, `#print Not`, `#print Eq`
show exactly what "proving a conjunction" or "using an implication" means:

* `And` has one constructor; `Or` has two; `Not p` is *defined* as `p → False`;
  `Eq` has exactly one constructor, `rfl`.
* `rfl` proves only **definitional** equality. `n + 0 = n` is `rfl`, but
  `0 + n = n` is not (Lean's `Nat.add` recurses on its second argument) and needs
  a proof — this distinction is the hinge for dependent types in Chapter 4.

You meet the two styles side by side: proof *terms* (`fun h => ⟨h.2, h.1⟩`) and
tactic scripts (`by intro ...; exact ...`). The script just builds the term.

## Chapter 3 — Induction and correctness

**File:** `LeanTutorial/Chapter03_Induction.lean`

`induction` and structural recursion are two views of one induction principle.
We prove structural facts about the tree — `size_map`,
`(toList t).length = size t` — and then the key law of a binary search tree:
`member (insert t x) x = true`. The proofs are intentionally honest: a case split
on the comparisons, with `insert` and `member` forced to take the same branch.

You learn `induction ... with`, the induction hypotheses `ihl`/`ihr`, `rw` with
`ite_eq_left`/`ite_eq_right`, `rcases`, and where `omega` finishes the
arithmetic. The ordered operations are specialized to `BST Nat` so the core proofs
stay tractable without needing an ordering invariant.

## Chapter 4 — Dependent types

**File:** `LeanTutorial/Chapter04_Dependent.lean`

The feature mainstream FP lacks: types that mention *values*. We leave trees and
use the canonical example, a **length-indexed vector** `Vec α n`.

* `head : Vec α (n + 1) → α` — partiality expressed in the type; no `Option`.
* `map : Vec α n → Vec β n` — length preservation is guaranteed by the type
  checker, with no separate proof obligation.
* `get : (v : Vec α n) → Fin n → α` — indexing with an in-bounds index type; no
  run-time bounds check, and out-of-bounds indices are impossible to construct.
* `{ n : Nat // n ≠ 0 }` bans zero *statically*, versus `Option Nat` which defers
  the check to run time.

(A detail worth internalizing: `append`'s result index is `n + m` rather than
`m + n`, because dependent matching only sees *definitional* equalities and
`Nat.add` unfolds on its second argument — the Chapter 2 hinge, cashed in.)

## Chapter 5 — A look at the mathematics

**File:** `LeanTutorial/Chapter05_Math.lean`

Everything so far used only Lean's core. Its ecosystem, however, is centred on
**Mathlib**: a vast, machine-checked library of mathematics plus very strong
automation. This chapter is a small taste:

* `ring` proves identities in any commutative ring by normalization;
  `norm_num` evaluates concrete arithmetic; `positivity` and `linarith` handle
  inequalities and linear facts.
* A real theorem, by the same `induction` you already know —
  `∑ i ∈ range n, (2 * i + 1) = n ^ 2`, i.e. the sum of the first `n` odd numbers
  is `n²`.

This is enough to see why "Lean as a proof assistant for real mathematics" is
such a hot topic. The chapter builds on demand, so the core tour stays
dependency-free.

---

## Exercises

Each chapter ends with a handful of small holes marked `sorry` (`sorry` is Lean's
"admit": the file still type-checks, with a warning, so you can fill them in one at
a time and watch the warnings disappear). They are incremental — later ones reuse
earlier definitions:

* **Ch. 1** — `height`, `count`, `mirror`.
* **Ch. 2** — `or_comm`, `not_and_self`, a definitional equality, `0 * n = 0`.
* **Ch. 3** — `toList` commutes with `map`; `insert` never shrinks a tree.
* **Ch. 4** — `replicate`, `tail`, `sum`.
* **Ch. 5** — a sum of evens; a polynomial identity by `ring`.

```bash
lake env lean LeanTutorial/Chapter01_Data.lean   # do the exercises in place
lake build LeanTutorial.Solutions                # check your work against Solutions.lean
```

Answers are both commented next to each hole and collected in
`LeanTutorial/Solutions.lean`.

---

## Cheat sheet

| Goal | Tactic / term |
|------|----------------|
| Type / evaluate / inspect | `#check`, `#eval`, `#print`, `#synth` |
| Build an implication | `intro h` (tactic) / `fun h => ...` (term) |
| Use an implication | `apply f` / `exact f h` |
| Conjunction | `constructor` / `⟨a, b⟩` |
| Disjunction | `left`/`right` / `Or.inl`, `Or.inr` |
| Case split | `cases h`, `rcases h with ⟨a, b⟩`, `obtain`, `by_cases` |
| Rewrite | `rw [h]`, `simp [f]`, `simpa using h` |
| If-then-else | `ite_eq_left h`, `ite_eq_right h` |
| Linear arithmetic (core) | `omega` |
| Decidable closed goal | `decide` |
| Induction | `induction n with \| zero => ... \| succ n ih => ...` |
| Termination | `termination_by ...`, `decreasing_by`, `partial def` |
| Mathlib automation | `ring`, `linarith`, `norm_num`, `positivity` |

---

## Going further

* **Mathlib** is already a dependency for Chapter 5 (pinned to `v4.34.1` to match
  the toolchain). To use it in other files, `import Mathlib`. To update, run
  `lake update && lake exe cache get`.
* **Reading:**
  * *Theorem Proving in Lean 4* — the standard reference.
  * *Functional Programming in Lean* — programming-first, by the Lean team.
  * *Mathematics in Lean* — doing real math with Mathlib.
* **Practice:** the [Natural Number Game](https://adam.math.hhu.de/) and other
  Lean game servers give a gamified route through the same ideas.
* **The Lean FRO / community:** <https://lean-lang.org> and the Zulip chat.
