import Definitions.Def_WE_L1Homogenize

open AdvancedEncryption.WE.L1Homogenize

/-- Exact factor-2 arithmetic obstruction for naive Kannan homogenization:
whenever `D ≤ 2 * w`, the YES-instance bound `r + w` and NO-instance bound `D`
cannot satisfy PR #312's strict factor-2 `L1-GapSVP` separation `2 * (r + w) < D`. -/
theorem AdvancedEncryption.WE.L1Homogenize.kannan_factor2_obstruction
    (r D w : ℕ)
    (hw : D ≤ 2 * w) :
    ¬ (2 * (r + w) < D) := by
  sorry
