-- Entry point for the compiled executable (`lake exe lean-tutorial`).  This
-- runs as *compiled* code, unlike `#eval`, which interprets expressions while
-- the file is being checked.
import LeanTutorial

open Chapter03

def main : IO Unit := do
  IO.println "Lean 4 tutorial — a compiled Lean program."
  let t : BST Nat := insert (insert (insert .leaf 5) 3) 8
  IO.println s!"inorder   = {t.toList}"
  IO.println s!"size      = {t.size}"
  IO.println s!"member 5  = {member t 5}"
  IO.println s!"member 4  = {member t 4}"
