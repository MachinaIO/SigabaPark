import Definitions.Def_Foundations_FiniteDist
import Definitions.Def_Foundations_PRG
import CslibFrontier.Crypto.Primitives.PRG.NextBit

open Foundations SigabaNeo Cslib.Crypto.PRG Cslib.Probability.PMF

theorem solution (p : Foundations.PRG.Params) (impl : Impl Foundations.PRG.sig)
    (G : Generator (Fin p.seedLen → Bool) (Fin p.outLen → Bool))
    (hG : ∀ s, Foundations.PRG.gen p impl (List.ofFn s) = PMF.pure (List.ofFn (G s)))
    (A : Machine) (hm : 0 < p.outLen) :
    let test := fun w : Fin p.outLen → Bool =>
      (A.run (Foundations.PRG.challengeWord p (List.ofFn w))).map fun z => decide (z = [true])
    ∃ i, |A.acceptProb (Foundations.PRG.realInstance p impl) -
          A.acceptProb (Foundations.PRG.idealInstance p)| / p.outLen ≤
      G.predictionAdvantage i (nextBitPredictor test i) := by
  intro test
  let enc := fun w : Fin p.outLen → Bool => Foundations.PRG.challengeWord p (List.ofFn w)
  have hreal : Foundations.PRG.realInstance p impl = G.outputDist.map enc := by
    unfold Foundations.PRG.realInstance Generator.outputDist
    change (((uniformOfFintype (Fin p.seedLen → Bool)).map List.ofFn).bind _) = _
    rw [PMF.bind_map]
    simp [hG,PMF.map,Function.comp_def,PMF.bind_bind,enc]
  have hideal : Foundations.PRG.idealInstance p =
      (uniformOfFintype (Fin p.outLen → Bool)).map enc := by
    unfold Foundations.PRG.idealInstance
    change (((uniformOfFintype (Fin p.outLen → Bool)).map List.ofFn).map _) = _
    rw [PMF.map_comp]
    rfl
  rw [hreal,hideal, ← FiniteDist.encoded_mass G.outputDist enc A,
    ← FiniteDist.encoded_mass (uniformOfFintype (Fin p.outLen → Bool)) enc A]
  exact G.exists_div_le_predictionAdvantage test hm
