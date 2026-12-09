import Definitions.Def_Foundations_Game
import CslibFrontier.Crypto.Primitives.PRG.NextBit

open Foundations Cslib.Crypto.PRG Cslib.Probability.PMF

theorem Foundations.NextBit.prediction_identity {S : Type} (joint : PMF (S × Bool)) (d : S → Bool → PMF Bool) :
    ((joint.bind fun xb => (guessOfDistinguisher (d xb.1)).map fun g => decide (g = xb.2)) true).toReal =
      1/2 + ((joint.bind fun xb => d xb.1 xb.2) true).toReal -
        ((joint.bind fun xb => (uniformOfFintype Bool).bind (d xb.1)) true).toReal := by
  sorry
