import Definitions.Def_Foundations_ThresholdBLSShamirTrial

namespace Foundations.ThresholdBLSShamirTrial
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity ThresholdBLSOracle
open ThresholdBLSShamirShape ThresholdBLSSelectedArithmetic ThresholdBLSChoiceKernel Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (A : Adversary) (cap : Limits)

theorem _root_.solution (c : Choice) (hn : c.n≤cap.roster) (hd : c.d≤cap.dimension) (u r : Fin cap.dimension → F P)
    (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P) (Q : ℕ) (I : Machine)
    (fit : (flatRecord P cap c hd u r k).length≤I.time) :
    process P code A cap I k H Q (flatRecord P cap c hd u r k)=play P code A c k H Q
      (ThresholdBLSRectangularKernel.restrict hd r+field P k • ThresholdBLSRectangularKernel.restrict hd u) := by
  apply Foundations.ThresholdBLSShamirTrial.played <;> assumption
end Foundations.ThresholdBLSShamirTrial
