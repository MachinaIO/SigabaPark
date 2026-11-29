import Definitions.Def_WE_L1Homogenize

open AdvancedEncryption.WE.L1Homogenize

theorem solution
    (r D w : ℕ)
    (hw : D ≤ 2 * w) :
    ¬ (2 * (r + w) < D) := by
  omega
