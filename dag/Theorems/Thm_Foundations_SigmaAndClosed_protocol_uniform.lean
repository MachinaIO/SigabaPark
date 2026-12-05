import Definitions.Def_Foundations_SigmaAndClosedSecurity

open SigabaNeo Foundations Foundations.SigmaProtocol Foundations.SigmaAndABI Foundations.SigmaAndClosed

theorem Foundations.SigmaAndClosed.protocol_uniform :
    ∃ C d : ℕ,∀ (R S : Relation) (p : Params) (A B : Interface),
      Branch R p A → Branch S p B →
      Correct R p A.impl → Correct S p B.impl →
      SpecialSound R p A.impl → SpecialSound S p B.impl →
      SpecialHVZK R p A.impl → SpecialHVZK S p B.impl →
      let J := impl R S p A B
      Correct (conjR R S) p J ∧ SpecialSound (conjR R S) p J ∧ SpecialHVZK (conjR R S) p J ∧
      SigmaProtocol.cost J ≤ C*(SigmaAndClosedCost.size (SigmaAndClosedPacket.input A B (paramsWord (conjR R S) p) p.chalLen)+1)^d := by
  sorry
