import Definitions.Def_Foundations_Schnorr_Machines

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : SigmaProtocol.Params) (t : ℕ), P.Valid →
      2 ^ p.chalLen ≤ P.q →
      ∃ impl : Impl SigmaProtocol.sig, Schnorr.Laws P p t impl ∧
        SigmaProtocol.cost impl ≤ C * (P.width + t + p.secBits + p.chalLen + 1) ^ d :=
  SchnorrM.machines_exist
