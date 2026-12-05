import Definitions.Def_Foundations_SigmaSoundness

open Foundations SigabaNeo

theorem Foundations.SigmaSoundness.specialSound_bound
    (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (impl : Impl SigmaProtocol.sig)
    (hs : SigmaProtocol.SpecialSound R p impl) (A : PMF (SigmaSoundness.Strategy R)) :
    SigmaSoundness.game p impl A true ≤ (2 ^ p.chalLen : ENNReal)⁻¹ := by
  sorry
