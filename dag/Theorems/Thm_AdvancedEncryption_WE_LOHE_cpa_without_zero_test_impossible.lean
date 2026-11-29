import Definitions.Def_WE_LOHE

open AdvancedEncryption.WE.LOHE

theorem AdvancedEncryption.WE.LOHE.cpa_without_zero_test_impossible
    {CT : Type} [Fintype CT]
    (p0 p1 dec : CT → ℚ)
    (ε : ℚ)
    (hdec : ∀ ct : CT, 0 ≤ dec ct ∧ dec ct ≤ 1)
    (hcpa : ∑ ct : CT, |p0 ct - p1 ct| ≤ ε) :
    |(∑ ct : CT, dec ct * p0 ct) - (∑ ct : CT, dec ct * p1 ct)| ≤ ε := by sorry
