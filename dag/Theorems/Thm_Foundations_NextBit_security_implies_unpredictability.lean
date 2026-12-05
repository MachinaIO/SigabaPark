import Definitions.Def_Foundations_NextBitForward

open Foundations SigabaNeo Cslib Cslib.Probability.PMF NextBitForward

theorem Foundations.NextBit.security_implies_unpredictability (p : PRG.Params) (im : Impl PRG.sig) (hl : 0<p.outLen) (hf : PRG.WellFormed p im)
    (hs : PRG.Secure p im) (A : Machine 1) :
    IndistBits p.secBits (budget p A) (PRG.predWinProb p im A) (1/2) := by
  sorry
