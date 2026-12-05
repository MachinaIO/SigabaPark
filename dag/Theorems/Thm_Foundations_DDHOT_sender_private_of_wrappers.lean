import Definitions.Def_Foundations_Impl_DDHOT_Reduction

open SigabaNeo Foundations Foundations.DDHOT

theorem Foundations.DDHOT.sender_private_of_wrappers (P : DLog.ZpParams) (secBits t k F : ℕ)
    (I : Impl OT.sig) (hv : P.Valid) (h : Laws P secBits t I) (hk : DLog.ddh.HardAt P k)
    (wrap : ∀ (σ i j : Bool) (A : Machine), ∃ B : Machine,
      WrapperLaw P t σ i j A B ∧ B.cost ≤ F * A.cost)
    (hcost : 2^(secBits + 6) * F ≤ 2^k)
    (hcoins : 2^(secBits + 8) * P.q^2 ≤ 2^(2*t)) :
    OT.SenderPrivate (params secBits t) I := by
  sorry
