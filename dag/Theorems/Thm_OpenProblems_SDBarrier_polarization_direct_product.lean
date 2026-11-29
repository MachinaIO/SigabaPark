import Definitions.Def_Open_SDBarrier

open OpenProblems.SDBarrier

theorem OpenProblems.SDBarrier.polarization_direct_product
    {Ω : Type*} [Fintype Ω]
    (p q : Ω → ℝ) (hp : isProbDist p) (hq : isProbDist q) (k : ℕ) :
    1 - (Real.sqrt (1 - (tvDist p q) ^ 2)) ^ k ≤ tvDist (prodDist k p) (prodDist k q) := by sorry
