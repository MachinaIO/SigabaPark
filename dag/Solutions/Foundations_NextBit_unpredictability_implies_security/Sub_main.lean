import Definitions.Def_Foundations_NextBitTransfer

open Foundations SigabaNeo Cslib Cslib.Probability.PMF NextBitHybrid

theorem solution (p : Foundations.PRG.Params) (im : Impl Foundations.PRG.sig)
    (hf : Foundations.PRG.WellFormed p im) (hu : Foundations.PRG.Unpredictable p im)
    (A : Machine) :
    |A.acceptProb (Foundations.PRG.realInstance p im) - A.acceptProb (Foundations.PRG.idealInstance p)| ≤
      p.outLen * Real.sqrt ((factor p : ℝ)*A.cost/2^p.secBits) := by
  exact NextBitHybrid.secure p im hf hu A
