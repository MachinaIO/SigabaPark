import Definitions.Def_Foundations_Impl_DDHOT_Hybrid

open Cslib.Probability Foundations Foundations.DDHOT

theorem Foundations.DDHOT.ideal_reply (P : DLog.ZpParams) [NeZero P.q] (σ i j i' j' : Bool)
    (h : (if σ then j else i) = (if σ then j' else i')) (α β : ZMod P.q) :
    (PMF.uniformOfFintype (ZMod P.q)).map (hybridReply P σ i j α β) =
      (PMF.uniformOfFintype (ZMod P.q)).map (hybridReply P σ i' j' α β) := by
  sorry
