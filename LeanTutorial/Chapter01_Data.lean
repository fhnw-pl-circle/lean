/-
================================================================================
Chapter 1 — Data and totality
================================================================================

Lean is a purely functional language, so we start where any functional
programmer starts: defining data and functions over it.  Two things here are
Lean-specific and worth watching carefully.

* `inductive` are sum types.  From your constructors, Lean derives
  a **recursion/induction principle** — the very same
  object you will use to *prove* things about the data in Chapter 3.  Data and
  proofs are not separate features.

* Lean is **total by default**: every function must be shown to terminate.
  Some functions are accepted automatically (structural recursion); the rest need a termination measure.

The running example for the whole tutorial is a binary search tree.
-/

-- `#eval e` evaluates `e` and prints the result; `#check e` prints `e`'s type.
-- These are *commands* provided by Lean's metaprogramming layer.
-- If you have not already, open the **Lean InfoView** (`ctrl + shift + p` -> Lean 4: InfoView: Toggle InfoView)
#eval 6 * 7
#check Nat
#check Nat.add

/- ---------------------------------------------------------------------------
  `inductive`: declaring data
--------------------------------------------------------------------------- -/

-- An `inductive` type is given by a list of *constructors* after `where`.
-- `BST` is polymorphic: `BST α` is a tree whose elements have type `α`.
-- A value is either `leaf`, or a `node` with a left subtree, an element, and a
-- right subtree.
inductive BST (α : Type) where
  | leaf : BST α
  | node : BST α → α → BST α → BST α
deriving Repr

-- `BST` itself is a function from types to types (a *type constructor*):
#check BST            -- Type → Type
-- Each constructor is a function that builds a value:
#check BST.leaf       -- {α : Type} → BST α
#check BST.node       -- {α : Type} → BST α → α → BST α → BST α

-- `#print` shows a type and its constructors.
#print BST

/- ---------------------------------------------------------------------------
  Functions by (structural) recursion
--------------------------------------------------------------------------- -/

-- `namespace` prefixes the definitions below with `BST`, so they become
-- `BST.size`, `BST.toList`, ...  That is what makes *dot notation* work:
-- for `t : BST α`, the expression `t.size` means `BST.size t`.
namespace BST

-- Function parameters can be named or not depending if they are before or after the colon `:`.
-- Matching is done on the latter.

def foo (a : Nat) : Nat -> Nat
  | 0 => a
  | n => a + n

-- Pattern matching is written with `|`.  `.leaf` and `.node` are the constructors.
def size : BST α → Nat
  | .leaf       => 0
  | .node l _ r => l.size + r.size + 1

def toList : BST α → List α
  | .leaf       => []
  | .node l x r => toList l ++ [x] ++ toList r

def map (f : α → β) : BST α → BST β
  | .leaf       => .leaf
  | .node l x r => .node (map f l) (f x) (map f r)

end BST

-- A small example.  Try `#eval`'ing each line yourself.
def sample : BST Nat :=
  .node (.node .leaf 1 .leaf) 2 (.node .leaf 3 .leaf)

#eval sample              -- the tree, via the derived `Repr`
#eval sample.size         -- 3
#eval sample.toList       -- [1, 2, 3]
#eval sample.map (· * 10) -- every element multiplied by 10

/- ---------------------------------------------------------------------------
  Totality: when structural recursion is not enough
--------------------------------------------------------------------------- -/

-- But Lean's checker is not omniscient.  The Euclidean algorithm recurses on the
-- *computed* value `a % (b + 1)`, which is not a subterm of anything, so the
-- automatic check fails and we must state a measure ourselves.  `termination_by b`
-- says "the second argument decreases"; `decreasing_by` then proves
-- the goal `a % b < b` when `b ≠ 0`. `Nat.mod_lt` proves it for `0 < b`,
-- `Nat.pos_of_ne_zero` proves `b ≠ 0 → 0 < b`.

def gcd (a : Nat) (b : Nat) : Nat :=
  if _h : b = 0 then a else gcd b (a % b)
  termination_by b
  decreasing_by
    -- One obligation per recursive call: show the measure decreased.
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

#eval gcd 12 18      -- 6
#eval gcd 1071 462   -- 21

-- If you cannot justify termination or want an infinite loop `partial` opts out.
-- The cost is real: a `partial` function has no usable equations, so you
-- can never prove anything about it.
partial def inf (n : Nat) : Nat :=
  inf n+1

/- ---------------------------------------------------------------------------
  Your turn
--------------------------------------------------------------------------- -/

-- Replace the `sorry`s with implementations.
-- Solutions are in `Solutions.lean`.
set_option warn.sorry false

namespace BST

/-- 1.1  The *height* of a tree: the number of levels, with `leaf` of height 0. -/
def height : BST α → Nat := sorry

/-- 1.2  Count how many times `y` occurs in the tree.  Use `if x = y then 1 else 0`. -/
def count (y : Nat) : BST Nat → Nat := sorry

/-- 1.3  Mirror a tree: swap the left and right subtrees everywhere. -/
def mirror : BST α → BST α := sorry

end BST
