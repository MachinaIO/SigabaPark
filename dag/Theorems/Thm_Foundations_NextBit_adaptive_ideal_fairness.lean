import Definitions.Def_Foundations_AdaptiveNextBit

open Foundations SigabaNeo Cslib Cslib.Probability.PMF AdaptiveNextBit

theorem Foundations.NextBit.adaptive_ideal_fairness (p : Foundations.PRG.Params) (hl : 0<p.outLen) (c : P) :
    uniformGame p c true = 2⁻¹ := by
  sorry
