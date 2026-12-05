import Definitions.Def_Foundations_Impl_DDHOT

open SigabaNeo Foundations Foundations.DDHOT

theorem Foundations.DDHOT.correct (P : DLog.ZpParams) (hP : P.Valid) (secBits t : ℕ) (I : Impl OT.sig)
    (h : Laws P secBits t I) : OT.Correct (params secBits t) I := by
  sorry
