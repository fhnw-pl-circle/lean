/-
================================================================================
Chapter 1 — Data and totality                                    (⏱ ~10 min)
================================================================================

Lean is a purely functional language, so we start where any functional
programmer starts: defining data and functions over it.  Two things here are
Lean-specific and worth watching carefully.

* `inductive` is the *only* way to introduce a new kind of data.  From your
  constructors, Lean derives a **recursion/induction principle** — the very same
  object you will use to *prove* things about the data in Chapter 3.  Data and
  proofs are not separate features.

* Lean is **total by default**: every function must be shown to terminate.  This
  is the biggest everyday difference from Haskell.  Some functions are accepted
  automatically (structural recursion); the rest need a termination measure.

The running example for the whole tutorial is a binary search tree.
-/

-- `#eval e` evaluates `e` and prints the result; `#check e` prints `e`'s type.
-- These are *commands* provided by Lean's metaprogramming layer.
#eval 6 * 7
#check Nat
#check Nat.add

/- ---------------------------------------------------------------------------
  `inductive`: declaring data
--------------------------------------------------------------------------- -/

-- An `inductive` type is given by a list of *constructors* after `where`.
-- `BST` is polymorphic: `BST α` is a tree whose elements have type `α`.
-- A value is either `leaf`, or a `node` with a left subtree, an element, and a
-- right subtree.  Those are the *only* ways to build a `BST`.
inductive BST (α : Type) where
  | leaf : BST α
  | node : BST α → α → BST α → BST α
deriving Repr

-- `BST` itself is a function from types to types (a *type constructor*):
#check BST            -- Type → Type
-- Each constructor is a function that builds a value:
#check BST.leaf       -- {α : Type} → BST α
#check BST.node       -- {α : Type} → BST α → α → BST α → BST α

-- `#print` shows everything Lean generated, including the *recursor*
-- `BST.rec`.  We will meet it again when we prove theorems by induction.
#print BST

-- `deriving Repr` asked Lean to *generate* a `Repr` instance so `#eval` can
-- display trees.  `deriving` is code generation: `BEq`, `Hashable`,
-- `Inhabited`, `DecidableEq`, ... can all be derived the same way.

/- ---------------------------------------------------------------------------
  Functions by (structural) recursion
--------------------------------------------------------------------------- -/

-- `namespace` prefixes the definitions below with `BST`, so they become
-- `BST.size`, `BST.toList`, ...  That is what makes *dot notation* work:
-- for `t : BST α`, the expression `t.size` means `BST.size t`.
namespace BST

-- Pattern matching is written with `|`.  `.leaf` and `.node` are the
-- constructors; the leading dot lets Lean infer which type they belong to.
-- This definition is accepted because every recursive call is on an immediate
-- *subterm* of the input — *structural recursion*.
def size : BST α → Nat
  | .leaf       => 0
  | .node l _ r => l.size + r.size + 1

-- The inorder traversal, as a list.  `++` is list append; `[x]` is a singleton.
def toList : BST α → List α
  | .leaf       => []
  | .node l x r => toList l ++ [x] ++ toList r

-- `map` changes the element type `α` to `β`; note the type `BST α → BST β`.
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

-- `size`, `toList` and `map` were accepted for free.  Not every sensible
-- function is structural.  Merging two *ordered* trees recurses into `r1` and,
-- separately, into `l2` — neither is a subterm of a single argument — so Lean
-- cannot check it structurally.  We supply a *measure* instead: the sum of the
-- two sizes strictly decreases on every recursive call.

namespace BST

def merge : BST Nat → BST Nat → BST Nat
  | t, .leaf => t
  | .leaf, t => t
  | .node l1 x1 r1, .node l2 x2 r2 =>
    if x1 < x2 then .node l1 x1 (merge r1 (.node l2 x2 r2))
    else .node (merge (.node l1 x1 r1) l2) x2 r2
termination_by t1 t2 => size t1 + size t2
decreasing_by
  -- One obligation per recursive call: the measure must have decreased.
  all_goals simp <;> simp only [size] <;> omega

end BST

#eval (BST.merge (BST.node .leaf 1 (.node .leaf 3 .leaf))
                  (BST.node .leaf 2 .leaf)).toList   -- [1, 2, 3]

-- If you cannot justify termination — or simply do not care — `partial` opts
-- out.  The cost is real: a `partial` function has no usable equations, so you
-- can never prove anything about it.  `%`, `≤`, `/` are the usual operators.
partial def collatz (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else if n % 2 = 0 then collatz (n / 2) + 1
  else collatz (3 * n + 1) + 1

#eval collatz 27

/- ---------------------------------------------------------------------------
  Your turn
--------------------------------------------------------------------------- -/

-- The holes below use `sorry`, Lean's "admit": the file still type-checks, but
-- the definition is not really there.  Fill them in, then check your work
-- against `Solutions.lean`.  (We silence the "uses sorry" warning for the
-- exercise holes so the file stays quiet.)
set_option warn.sorry false

namespace BST

/-- 1.1  The *height* of a tree: the number of levels, with `leaf` of height 0. -/
def height : BST α → Nat := sorry

-- Solution:
-- def height : BST α → Nat
--   | .leaf       => 0
--   | .node l _ r => max (height l) (height r) + 1

/-- 1.2  Count how many times `y` occurs in the tree.  Use `if x = y then 1 else 0`. -/
def count (y : Nat) : BST Nat → Nat := sorry

-- Solution:
-- def count (y : Nat) : BST Nat → Nat
--   | .leaf       => 0
--   | .node l x r => (if x = y then 1 else 0) + count y l + count y r

/-- 1.3  Mirror a tree: swap the left and right subtrees everywhere. -/
def mirror : BST α → BST α := sorry

-- Solution:
-- def mirror : BST α → BST α
--   | .leaf       => .leaf
--   | .node l x r => .node (mirror r) x (mirror l)

end BST
