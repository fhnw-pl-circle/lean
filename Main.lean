-- The executable entry point.  `lake exe lean-tutorial` runs this *compiled*
-- code, in contrast to `#eval`, which interprets expressions at build time.
import LeanTutorial

def main : IO Unit := do
  IO.println "Lean 4 tutorial — compiled native executable."
  IO.println s!"Hello, {hello}!"
  Effects.greet
