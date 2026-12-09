import Definitions.Def_Foundations_ThresholdBLSSelectedCosts

namespace Foundations.ThresholdBLSSelectedCosts
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing MerkleBounds GQCost ShamirRoot
open RSAHashStages RSAHashWires ThresholdBLSBudgetRules ThresholdBLSRowTape ThresholdBLSTwistPorts
open ThresholdBLSLinear Cslib.Crypto.Protocols.SecretSharing
variable {ι : Type} {z : ι → ℕ}
variable (P : ι → Certified.Params) (n d t : ι → ℕ)

theorem _root_.solution (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hd : Poly z d) (ht : Poly z t) :
    Poly z (fun i => (ThresholdBLSMaskTape.machine (P i) (t i) (d i) (ThresholdBLSSetupMatrix.resize (P i) (d i)).M).cost) := by
  apply Foundations.ThresholdBLSSelectedCosts.sample <;> assumption
end Foundations.ThresholdBLSSelectedCosts
