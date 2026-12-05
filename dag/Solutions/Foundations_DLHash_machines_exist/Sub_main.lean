import Definitions.Def_Foundations_DLHash_Machines

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (secBits t : ℕ), P.Valid →
      ∃ impl : Impl CRHash.sig,
        DLHash.Laws P secBits impl (NumberKit.expSampler P.q t) ∧
        CRHash.cost impl ≤ C * (P.width + t + secBits + 1) ^ d :=
  DLHashMach.machines_exist
