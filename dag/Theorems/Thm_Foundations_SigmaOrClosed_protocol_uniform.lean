import Definitions.Def_Foundations_SigmaOrClosedSecurity
import Definitions.Def_Foundations_SigmaOrClosedABICost

open SigabaNeo Foundations Foundations.SigmaProtocol Foundations.SigmaAndABI Foundations.SigmaAndClosed

theorem Foundations.SigmaOrClosed.protocol_uniform :
    ∃ C d : ℕ, ∀ (R S : Relation) (p : Params) (A B : Interface),
      Branch R p A → Branch S p B →
      SpecialSound R p A.impl → SpecialSound S p B.impl →
      SpecialHVZK R p A.impl → SpecialHVZK S p B.impl →
      let T := SigmaOrClosedABI.relation R S
      let pw := paramsWord T p
      let J := SigmaOrClosedABI.implementation A B pw p.chalLen
      Correct T p J ∧ SpecialSound T p J ∧ SpecialHVZK T p J ∧
        SigmaProtocol.cost J ≤ C*(SigmaAndClosedCost.size (SigmaAndClosedPacket.input A B pw p.chalLen)+1)^d := by
  sorry
