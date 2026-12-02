# Lean 4 in an Hour

A guided tour of Lean 4 for computer scientists who already know a functional
language (Haskell, OCaml, F#, Scala, ...). It is not a general programming
tutorial: it assumes you know recursion, algebraic data types, polymorphism,
higher-order functions, type classes, and monads. The focus is on the things
that make Lean *different* — the features that are hard or impossible to find
in mainstream FP.

Everything here is runnable and verified against **Lean 4.34.1** (see
`lean-toolchain`).

---

## 0. Why Lean is unusual (read this first — 3 min)

Lean is a **dependently typed, purely functional language** that is simultaneously
a **proof assistant**. Six things to watch for as you go through the chapters:

| # | Feature | Where |
|---|---------|-------|
| 1 | **Propositions are types, proofs are programs** (Curry–Howard), using the *same* type checker as ordinary code | Ch. 3 |
| 2 | **Dependent types**: types can mention values, so invariants like "a vector of length `n`" are checked statically | Ch. 6 |
| 3 | **Totality by default**: every function must terminate; partiality is an explicit opt-out (`partial`) | Ch. 2 |
| 4 | **Term mode *and* tactic mode**: write proofs as programs or as scripts; tactics are just metaprograms | Ch. 4 |
| 5 | **The language is extensible**: macros, custom syntax, custom tactics, `deriving` — the compiler is written in Lean | Ch. 7 |
| 6 | **It compiles to native code** through C; the same pure functions you prove things about run fast | Ch. 8 |

The punchline: in Lean a *program* and a *proof about that program* live in one
language, in one file, checked by one tool. That is the whole point.

---

## Setup

The repository is already a Lake project. You need `elan` (the Lean toolchain
manager); the pinned version installs itself on first use.

```bash
# one-time: install elan if you don't have it
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y

# from the Lean-Tutorial/ directory:
lake build            # type-check every chapter
lake exe lean-tutorial   # run the compiled demo program
```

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

## Roadmap (~60–75 minutes)

| Time | Chapter | File |
|------|---------|------|
| 8 min | 1. Functional core + universes + type classes | `LeanTutorial/Chapter01_Basics.lean` |
| 10 min | 2. Inductive types, pattern matching, **totality** | `LeanTutorial/Chapter02_Data.lean` |
| 10 min | 3. **Propositions as types** | `LeanTutorial/Chapter03_Propositions.lean` |
| 10 min | 4. Tactic mode and automation | `LeanTutorial/Chapter04_Tactics.lean` |
| 8 min | 5. Induction and recursion | `LeanTutorial/Chapter05_Induction.lean` |
| 10 min | 6. **Dependent types** | `LeanTutorial/Chapter06_Dependent.lean` |
| 8 min | 7. **Metaprogramming** / macros | `LeanTutorial/Chapter07_Metaprogramming.lean` |
| 6 min | 8. IO, `do`, native compilation | `LeanTutorial/Chapter08_Effects.lean` |
| as long as you like | Exercises | `LeanTutorial/Exercises.lean` + `Solutions.lean` |

Read a chapter, then run it:

```bash
lake env lean LeanTutorial/Chapter01_Basics.lean
```

`lake env lean <file>` checks one file and prints all `#eval`/`#check` output.

---

## Chapter 1 — The functional core

**File:** `LeanTutorial/Chapter01_Basics.lean`

Familiar ground, with three Lean-specific touches:

* `Nat` is arbitrary-precision, so `factorial 30` is exact. There is no separate
  bignum library.
* **Universes are first-class.** `Nat : Type`, `Type : Type 1`, `Type 1 : Type 2`,
  ... — the infinite tower is what makes "quantify over all types" sound.
* **Type classes are ordinary structures.** `Pretty` below is a structure whose
  fields are methods, and instances are values the elaborator finds
  automatically. `#synth Pretty Nat` asks it to search. This is the machinery
  that also powers the whole standard library's overloading.

You also meet the duality that runs through the whole language:

```lean
example : 2 + 2 = 4 := by decide   -- a *tactic* proof
example : 2 + 2 = 4 := rfl         -- the same claim as a *term*
```

Both produce a proof term; one is a script, the other is a program.

## Chapter 2 — Data and totality

**File:** `LeanTutorial/Chapter02_Data.lean`

`inductive` defines data types (and later, logic). Two things to notice:

* **Induction principles are generated, not fundamental.** `#print Tree.rec`
  shows the recursor Lean builds from your constructors. Structural recursion
  and induction are the *same* object.
* **Functions must terminate.** This is the biggest day-to-day difference from
  Haskell. `ackermann` is *not* structurally recursive, yet Lean accepts it once
  `decreasing_by` proves the lexicographic measure decreases. If you cannot or
  do not want to justify termination, `partial def` opts out — at the cost of
  losing all reasoning about the function.

Totality buys a lot: a total function is a function *with a proof of
termination*, and that proof is why you can use the function's equations in
later proofs.

## Chapter 3 — Propositions as types

**File:** `LeanTutorial/Chapter03_Propositions.lean`

The centrepiece. `And`, `Or`, `Not`, `Iff`, `Exists`, and even `Eq` are ordinary
inductive types / definitions:

* `Not p` is *defined* as `p → False`.
* `And` has one constructor; `Or` has two; so proving a conjunction is supplying
  two arguments and proving a disjunction is choosing a side.
* `Eq` has exactly one constructor, `rfl`, and it fires only for *definitional*
  equality (both sides reduce to the same term). `n + 0 = n` is `rfl`; `0 + n = n`
  is not (Lean's `Nat.add` recurses on its second argument) and needs induction
  in Chapter 5.

Because `Prop` is proof-irrelevant, any two proofs of the same proposition are
equal (`Subsingleton.elim`). That is why proofs can be erased at run time and why
you never get to "branch on which proof you have" when computing data.

## Chapter 4 — Tactics and automation

**File:** `LeanTutorial/Chapter04_Tactics.lean`

Proofs as raw terms get unreadable fast, so Lean has `by` blocks. The key mental
model: **a tactic script is a program that builds a proof term.** Tactics are
metaprograms (Chapter 7), and `#print` of a tactic-proved theorem shows the
ordinary term it produced.

Core toolkit: `intro`, `exact`, `apply`, `cases`, `constructor`, `rw`, `have`,
`obtain`, `<;>`. Automation available without any dependency:

* `simp` — a confluent, extensible normalizer. Add lemmas locally with `simp [f, g]`.
* `omega` — decision procedure for linear `Nat`/`Int` arithmetic.
* `decide` — evaluates any *decidable, closed* proposition in the kernel.
* `contradiction`, `simp_all`.

Even more (`ring`, `linarith`, `norm_num`, `positivity`, `tauto`, `aesop`) comes
from **Mathlib**; this project deliberately has no dependencies so it stays
lightweight and fully reproducible. Adding Mathlib is two lines in
`lakefile.toml` (see *Going further*).

## Chapter 5 — Induction and recursion

**File:** `LeanTutorial/Chapter05_Induction.lean`

`induction` and structural recursion are two views of one induction principle.
Highlights:

* `induction xs generalizing ys` — the technique for accumulator arguments; the
  naive statement is too weak, generalizing makes it provable.
* Induction works on your own types (`Tree.size_map`).
* `Nat.strongRecOn` gives strong/well-founded induction, where the hypothesis
  covers *all* smaller values (`parity`).

## Chapter 6 — Dependent types

**File:** `LeanTutorial/Chapter06_Dependent.lean`

This is the feature mainstream FP lacks. `Vec α n` is a list of type `α` whose
length is *part of its type*:

* `head : Vec α (n + 1) → α` — partiality expressed in the type; no `Option`.
* `map : Vec α n → Vec β n` — length preservation is guaranteed by the type
  checker, with no separate proof obligation.
* `get : (v : Vec α n) → Fin n → α` — indexing with an in-bounds index type; no
  run-time bounds check, and out-of-bounds indices are impossible to construct.

The `div` example makes the trade-off concrete: `{ n : Nat // n ≠ 0 }` bans zero
statically, versus `Option Nat` which defers the check to run time.

(A detail worth internalizing: `append`'s result index is `n + m` rather than
`m + n`, because dependent matching only sees *definitional* equalities and
`Nat.add` unfolds on its second argument. `n + m` and `m + n` are propositionally
equal but Lean wants the definitional form.)

## Chapter 7 — Metaprogramming

**File:** `LeanTutorial/Chapter07_Metaprogramming.lean`

Lean is written in Lean, and you can extend it:

* `macro` / `macro_rules` define new *term* notation (`square`, `ifzero`, custom
  infix).
* `syntax ... : command` + `macro_rules` defines new *commands* (`myeval`).
* `elab ... : tactic` defines new *tactics*, with access to the goal and context
  (`say`, `show_goal`).
* `deriving` is code generation you can literally extend.

This is why libraries like Mathlib can introduce pleasing notation and powerful
domain-specific automation. It also means `#check`, `#eval`, and `simp` are not
builtin magic — they are Lean programs.

## Chapter 8 — IO and native code

**File:** `LeanTutorial/Chapter08_Effects.lean`

Lean is pure; effects go through monads exactly as in Haskell. `IO α` is the
monad of side effects, `do` is `bind`/`pure` sugar, and `#eval` runs an `IO`
action at build time. Pure code cannot print, so the definitions you prove
theorems about can never be impure.

Finally, the same pure functions are **compiled to native code** via Lean's C
backend:

```bash
lake exe lean-tutorial
```

You are running compiled binaries, not an interpreter. `#eval` interprets for
convenience during development.

---

## Exercises

Open `LeanTutorial/Exercises.lean`. Each hole is a `sorry`; `sorry` is Lean's
"admit" — it type-checks but emits a warning, so you can fill the holes one at a
time and watch the warnings disappear.

```bash
lake env lean LeanTutorial/Exercises.lean     # do the exercises here
lake env lean LeanTutorial/Solutions.lean     # check your work
```

The exercises cover: defining a recursive function and proving a property by
induction, a propositional tautology, list reversal, a length-indexed
`replicate`, and writing your own macro.

---

## Cheat sheet

| Goal | Tactic / term |
|------|----------------|
| Type / evaluate / inspect | `#check`, `#eval`, `#print`, `#synth` |
| Build an implication | `intro h` (tactic) / `fun h => ...` (term) |
| Use an implication | `apply f` / `exact f h` |
| Conjunction | `constructor` / `⟨a, b⟩` |
| Disjunction | `left`/`right` / `Or.inl`, `Or.inr` |
| Case split | `cases h`, `rcases h with ⟨a, b⟩`, `obtain` |
| Rewrite | `rw [h]`, `simp [f]`, `simpa using h` |
| Linear arithmetic | `omega` |
| Decidable closed goal | `decide` |
| Induction | `induction n with \| zero => ... \| succ n ih => ...` |
| Strong induction | `induction n using Nat.strongRecOn` |
| Search a lemma | `exact?`, `apply?` (VS Code / Mathlib), `simp?` |

---

## Going further

* **Adding Mathlib** (the huge library of mathematics and tactics). Add to
  `Lean-Tutorial/lakefile.toml`:

  ```toml
  [[require]]
  name = "mathlib"
  scope = "leanprover-community"
  ```

  then `lake update && lake exe cache get`. This unlocks `ring`, `linarith`,
  `norm_num`, `positivity`, `aesop`, and a vast amount of formalized mathematics.

* **Reading:**
  * *Theorem Proving in Lean 4* — the standard reference.
  * *Functional Programming in Lean* — programming-first, by the Lean team.
  * *Mathematics in Lean* — doing real math with Mathlib.

* **Practice:** the [Natural Number Game](https://adam.math.hhu.de/) and other
  Lean game servers give a gamified route through the same ideas.

* **The Lean FRO / community:** <https://lean-lang.org> and the Zulip chat.
