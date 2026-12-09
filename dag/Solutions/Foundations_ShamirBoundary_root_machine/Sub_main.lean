import Definitions.Def_Foundations_ShamirBoundary

open Foundations Foundations.ShamirBoundary SigabaNeo.Lattices.Algo

theorem solution (L W : ℕ) (hL : 2 ≤ L) (hW : 2 ≤ W) :
    (algorithm L W).M.cost ≤ costBound L W ∧
    ∀ (n : ℕ) [NeZero n] (e f : ℤ) (w y : (ZMod n)ˣ),
      n < 2^L → e.natAbs < 2^W → f.natAbs < 2^W → f.natAbs.Coprime e.natAbs → w^e = y^f →
      ∃ x : (ZMod n)ˣ, x^e = y ∧ (algorithm L W).M.run
        (ShamirRoot.request L W n e.natAbs f.natAbs w y (decide (f < 0)) (decide (0 ≤ e))) =
          PMF.pure (SigabaNeo.encodeTuple [toBits L (x : ZMod n).val]) := by
  exact ⟨cost L W,fun n _ e f w y => complete L W n e f w y hL hW⟩
