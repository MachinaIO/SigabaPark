import Definitions.Def_Foundations_ThresholdBLSFlatInstall

namespace Foundations.ThresholdBLSFlatInstall
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity
open ThresholdBLSShamirShape ThresholdBLSSelectedArithmetic
variable (P : Certified.Params) (cap : Limits) (A : Adversary) (x : W) (t : ℕ)

theorem _root_.solution (c : Choice) (hn : c.n≤cap.roster) (hd : c.d≤cap.dimension) (hb : c.bits.length=c.n)
    (good : c.d<c.n ∧ c.n<P.val.q ∧ c.coalition.card≤c.d) (hs : c.word∈(A.select.run x).support)
    (k : BLSGroupROM.Scalar P) :
    ∃ u : Fin cap.dimension → F P,(selected P cap A x t).run (encodeTuple [c.word,P.val.g2 k.val])=
      (ThresholdBLSCoins.vector P t).map (fun r => ThresholdBLSShamirTrial.flatRecord P cap c hd u r k) := by
  apply Foundations.ThresholdBLSFlatInstall.valid <;> assumption
end Foundations.ThresholdBLSFlatInstall
