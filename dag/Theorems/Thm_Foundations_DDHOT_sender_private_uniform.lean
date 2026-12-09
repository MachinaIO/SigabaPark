import Definitions.Def_Foundations_Impl_DDHOT
import Definitions.Def_Foundations_DLog

open SigabaNeo Foundations Foundations.DDHOT

theorem Foundations.DDHOT.sender_private_uniform : ∃ K d : ℕ, 0 < K ∧ ∀ (P : DLog.ZpParams) (secBits t k : ℕ)
    (I : Impl OT.sig), P.Valid → Laws P secBits t I → DLog.ddh.HardAt P k →
    2 ^ (secBits + 6) * K * (P.width + secBits + t + 1)^d ≤ 2^k →
    2 ^ (secBits + 8) * P.q^2 ≤ 2^(2*t) → OT.SenderPrivate (params secBits t) I := by
  sorry
