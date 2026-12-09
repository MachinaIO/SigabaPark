import Definitions.Def_Foundations_ThresholdBLSSetupBudget

open Foundations Foundations.ThresholdBLSSetupBudget
open Cslib Turing SigabaNeo SigabaNeo.Tape.Prog Pairing ShamirRoot RSAHashStages RSAHashWires MerkleBounds GQCost
open ThresholdBLSBudgetRules ThresholdBLSRowTape ThresholdBLSLinear
variable {ι : Type} {z : ι → ℕ}
variable (P : ι → Certified.Params) (d n t : ι → ℕ)

theorem solution (M : ∀ i,ThresholdBLSSetupMatrix.Matrix (P i) (N:=n i) (d:=d i))
    (c : ∀ i, Fin (n i) → F (P i))
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hd : Poly z d) (hn : Poly z n) (ht : Poly z t) :
    Poly z (fun i => (ThresholdBLSSetupTape.machine (P i) (M i) (c i) (t i)).cost) := by
  exact Foundations.ThresholdBLSSetupBudget.setup P d n t M c hp hd hn ht
