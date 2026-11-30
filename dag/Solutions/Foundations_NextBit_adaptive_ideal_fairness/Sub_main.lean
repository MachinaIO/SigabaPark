import Definitions.Def_Foundations_AdaptiveNextBit

open Foundations SigabaNeo Cslib Cslib.Probability.PMF AdaptiveNextBit

theorem solution (p : Foundations.PRG.Params) (hl : 0<p.outLen) (c : P) :
    uniformGame p c true = 2⁻¹ := by
  exact AdaptiveNextBit.fair p hl c
