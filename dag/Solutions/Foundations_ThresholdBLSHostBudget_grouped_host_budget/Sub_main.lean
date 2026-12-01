import Definitions.Def_Foundations_ThresholdBLSHostBudget

open Foundations Foundations.ThresholdBLSHostBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Pairing MerkleBounds GQCost
open ShamirRoot RSAHashWires RSAHashStages ThresholdBLSBudgetRules ThresholdBLSRowTape GlueP GGMHM
variable {ι : Type} {z : ι → ℕ}
variable (P : ι → Certified.Params) (n b : ι → ℕ)
variable (c : (i : ι) → Fin (n i) → ℕ)

theorem solution (I : ι → Machine) (A : ι → Machine 2) (hi : Poly z (fun i => (I i).cost))
    (ha : Poly z (fun i => (A i).cost)) (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n)
    (hr : Poly z (fun i => (List.ofFn (c i)).sum)) :
    Poly z (fun i => (ThresholdBLSGroupMachine.machine (c i) (P i) (I i) (A i)).cost) := by
  exact Foundations.ThresholdBLSHostBudget.grouped P n c I A hi ha hp hn hr
