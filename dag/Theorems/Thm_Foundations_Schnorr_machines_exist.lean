import Definitions.Def_Foundations_Impl_Schnorr

open SigabaNeo Foundations

theorem Foundations.Schnorr.machines_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : SigmaProtocol.Params) (t : ℕ), P.Valid →
      2 ^ p.chalLen ≤ P.q →
      ∃ impl : Impl SigmaProtocol.sig, Schnorr.Laws P p t impl ∧
        SigmaProtocol.cost impl ≤ C * (P.width + t + p.secBits + p.chalLen + 1) ^ d := by
  sorry
