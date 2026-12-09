import Definitions.Def_Foundations_Impl_DDHOT
import Definitions.Def_Foundations_DLog

open SigabaNeo Foundations Foundations.DDHOT

theorem Foundations.DDHOT.receiver_private (P : DLog.ZpParams) (secBits t : ℕ) (I : Impl OT.sig)
    (hv : P.Valid) (h : Laws P secBits t I)
    (hbits : 2 ^ (secBits + 2) * P.q^2 ≤ 2^(2*t)) :
    OT.ReceiverPrivate (params secBits t) I := by
  sorry
