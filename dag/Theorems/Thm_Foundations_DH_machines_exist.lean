import Definitions.Def_Foundations_Impl_DH

open SigabaNeo Foundations

theorem Foundations.DH.machines_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : KeyExchange.Params) (t : ℕ), P.Valid →
      ∃ (impl : Impl KeyExchange.sig) (st : ℕ → List Bool),
        DH.Laws P p impl (NumberKit.expSampler P.q t) st ∧
        KeyExchange.cost impl ≤ C * (P.width + t + p.secBits + p.corrBits + 1) ^ d := by
  sorry
