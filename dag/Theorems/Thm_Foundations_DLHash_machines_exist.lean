import Definitions.Def_Foundations_Impl_DLHash

open SigabaNeo Foundations

theorem Foundations.DLHash.machines_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (secBits t : ℕ), P.Valid →
      ∃ impl : Impl CRHash.sig,
        DLHash.Laws P secBits impl (NumberKit.expSampler P.q t) ∧
        CRHash.cost impl ≤ C * (P.width + t + secBits + 1) ^ d := by
  sorry
