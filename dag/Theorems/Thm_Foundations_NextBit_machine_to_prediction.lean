import Definitions.Def_Foundations_FiniteDist
import Definitions.Def_Foundations_PRG
import CslibFrontier.Crypto.Primitives.PRG.NextBit

open Foundations SigabaNeo Cslib.Crypto.PRG Cslib.Probability.PMF

theorem Foundations.NextBit.machine_to_prediction (p : Foundations.PRG.Params) (impl : Impl Foundations.PRG.sig)
    (G : Generator (Fin p.seedLen → Bool) (Fin p.outLen → Bool))
    (hG : ∀ s, Foundations.PRG.gen p impl (List.ofFn s) = PMF.pure (List.ofFn (G s)))
    (A : Machine) (hm : 0 < p.outLen) :
    let test := fun w : Fin p.outLen → Bool =>
      (A.run (Foundations.PRG.challengeWord p (List.ofFn w))).map fun z => decide (z = [true])
    ∃ i, |A.acceptProb (Foundations.PRG.realInstance p impl) -
          A.acceptProb (Foundations.PRG.idealInstance p)| / p.outLen ≤
      G.predictionAdvantage i (nextBitPredictor test i) := by
  sorry
