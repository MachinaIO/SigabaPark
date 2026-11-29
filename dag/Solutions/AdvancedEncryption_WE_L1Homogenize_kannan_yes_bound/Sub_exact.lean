import Definitions.Def_WE_L1Homogenize

open AdvancedEncryption.WE.L1Homogenize

theorem solution
    (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (t : Fin m → ℤ) (w r : ℕ)
    (z : Fin n → ℤ)
    (h : l1Norm (fun i => (B.mulVec z) i - t i) ≤ r) :
    kannanEval B t w z 1 ≤ r + w := by
  unfold kannanEval
  simp only [one_mul, Int.natAbs_one]
  omega
