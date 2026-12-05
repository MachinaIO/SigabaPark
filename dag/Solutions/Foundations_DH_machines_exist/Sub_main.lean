import Definitions.Def_Foundations_DH_Machines

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : KeyExchange.Params) (t : ℕ), P.Valid →
      ∃ (impl : Impl KeyExchange.sig) (st : ℕ → List Bool),
        DH.Laws P p impl (NumberKit.expSampler P.q t) st ∧
        KeyExchange.cost impl ≤ C * (P.width + t + p.secBits + p.corrBits + 1) ^ d :=
  ⟨DHM.DHImpl.costC, 4, fun P p t hv =>
    ⟨DHM.DHImpl.impl P p t, DHM.DHImpl.st P, DHM.DHImpl.laws p t hv, DHM.DHImpl.cost_le p t⟩⟩
