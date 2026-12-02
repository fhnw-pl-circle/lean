/-
================================================================================
Chapter 2 — Inductive types, pattern matching, and total recursion  (⏱ ~10 min)
================================================================================

`inductive` is the single way to build data *and* to build the connectives of
logic (Chapter 3).  It generates constructors, a recursor (`Tree.rec`), and the
pattern-matching support.  Nothing here is bolted on: the eliminators are the
same objects you use to prove theorems about your data.
-/

inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α
deriving Repr

-- Opening the `Tree` namespace means the definitions below become `Tree.size`,
-- `Tree.map`, ...  That is what lets dot-notation (`l.size`) resolve them.
namespace Tree

-- Pattern matching on constructors, using the equation compiler.
def size : Tree α → Nat
  | .leaf       => 0
  | .node l _ r => l.size + r.size + 1

-- `#print` shows the recursor Lean generated for the type.  This is what makes
-- structural recursion and induction the *same* mechanism.
#print Tree.rec

-- `map` is structural recursion over a nested inductive type.
def map (f : α → β) : Tree α → Tree β
  | .leaf       => .leaf
  | .node l x r => .node (map f l) (f x) (map f r)

-- Build a small tree and inspect it.
def sample : Tree Nat :=
  .node (.node .leaf 1 .leaf) 2 (.node .leaf 3 .leaf)

#eval sample
#eval size sample
#eval map (· * 10) sample

/- ---------------------------------------------------------------------------
  Pattern matching with a decision (an ordered binary search tree)
--------------------------------------------------------------------------- -/

def insert [Ord α] : Tree α → α → Tree α
  | .leaf, x => .node .leaf x .leaf
  | .node l y r, x =>
    match compare x y with
    | .lt => .node (l.insert x) y r
    | .eq => .node l y r
    | .gt => .node l y (r.insert x)

def fromList [Ord α] (xs : List α) : Tree α :=
  xs.foldl insert .leaf

-- An *inorder* traversal turns the tree back into a sorted list.
def toList : Tree α → List α
  | .leaf       => []
  | .node l x r => toList l ++ [x] ++ toList r

#eval (fromList [3, 1, 2, 5, 4]).map toString
#eval toList (fromList [3, 1, 2, 5, 4])   -- [1, 2, 3, 4, 5]

end Tree

/- ---------------------------------------------------------------------------
  Mutual inductive types
--------------------------------------------------------------------------- -/

mutual
  /-- `n` is even. -/
  inductive Even : Nat → Prop where
    | zero: Even 0
    | succ: Odd n → Even (n + 1)

  /-- `n` is odd. -/
  inductive Odd : Nat → Prop where
    | succ: Even n → Odd (n + 1)
end

/- ---------------------------------------------------------------------------
  Totality is the headline difference from Haskell
--------------------------------------------------------------------------- -/

namespace Recursion

-- Lean rejects non-terminating and partial definitions unless you say so
-- explicitly.  A well-founded recursive function is accepted if you (or the
-- `decreasing_by` tactic) can justify it.  `Ackermann` is the classic example
-- that is *not* structurally recursive in any single argument.
def ackermann : Nat → Nat → Nat
  | 0,     n     => n + 1
  | m + 1, 0     => ackermann m 1
  | m + 1, n + 1 => ackermann m (ackermann (m + 1) n)
decreasing_by
  -- The lexicographic measure is (m, n); Lean discharges the obligations.
  all_goals simp_wf <;> omega

#eval ackermann 2 3     -- 9
#eval ackermann 3 4     -- 125

-- When you genuinely do not care (or cannot prove) termination, you can opt out
-- with `partial`.  The price: no equations to rewrite with, no reasoning.
partial def collatz (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else if n % 2 = 0 then collatz (n / 2) + 1
  else collatz (3 * n + 1) + 1

#eval collatz 27

-- Alternatively, give an explicit measure with `termination_by`.
def log2 (n : Nat) : Nat :=
  if h : n < 2 then 0 else log2 (n / 2) + 1
termination_by n
decreasing_by
  have hn : 0 < n := by omega
  exact Nat.div_lt_self hn (by decide)

#eval log2 1024

end Recursion
