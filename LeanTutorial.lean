-- Root of the `LeanTutorial` library.  Importing this pulls in the four
-- chapters that use only Lean core.  Chapter 5 (the Mathlib chapter) is kept
-- separate so that the default build stays fast: run it directly with
-- `lake env lean LeanTutorial/Chapter05_Math.lean`.
import LeanTutorial.Chapter01_Data
import LeanTutorial.Chapter02_Proofs
import LeanTutorial.Chapter03_Induction
import LeanTutorial.Chapter04_Dependent
