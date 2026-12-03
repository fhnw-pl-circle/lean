# PL Circle Lean

Lean ist eine funktionale Programmiersprache und ein Theorem Prover.

---

## Setup

Es steht ein Devcontainer zur Verfügung. Wenn darin zum ersten Mal ein `.lean` File geöffnet wird, sollte in VS Code ein Popup aufgehen, worüber die korrekte Lean Version installiert wird.

Alternativ kann man lokal auch die Lean 4 VS Code Extension lokal installieren und der Anleitung folgen.

Die `Lean InfoView` bietet hilfreiche Infos an der aktuellen Cursorposition.
In einem `by` Block wird jeweils das aktuelle Goal und the Hypothesen angezeigt.

---

## Roadmap

| Chapter | File |
|---------|------|
| 1. Data and totality | `LeanTutorial/Chapter01_Data.lean` |
| 2. Propositions, equality, and proofs | `LeanTutorial/Chapter02_Proofs.lean` |
| 3. Induction and correctness | `LeanTutorial/Chapter03_Induction.lean` |
| 4. Dependent types | `LeanTutorial/Chapter04_Dependent.lean` |
| 5. A look at the mathematics (Mathlib) | `LeanTutorial/Chapter05_Math.lean` |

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

## Resources

- [lean-lang.org](https://lean-lang.org/learn/)
- [Natural Number Game](https://adam.math.hhu.de/g/leanprover-community/nng4)
    - Gamified Beweisen auf den natürlichen Zahlen