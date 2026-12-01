import Definitions.Def_Foundations_ThresholdBLSShamirSetupBudget

open Foundations Foundations.ThresholdBLSShamirSetupBudget
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing MerkleBounds GQCost ShamirRoot
open RSAHashStages RSAHashWires ThresholdBLSBudgetRules ThresholdBLSRowTape ThresholdBLSTwistPorts
open ThresholdBLSLinear Cslib.Crypto.Protocols.SecretSharing
variable {ι : Type} {z : ι → ℕ}
variable (P : ι → Certified.Params) (n d t : ι → ℕ)
variable (p : ∀ i,Shamir.Params (F (P i)) (Fin (n i)))
open ThresholdBLSShamirRoutes Yao.PrepWriter Cascade.PacketRoute

theorem solution (b : ι → ℕ) (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n)
    (hd : Poly z (fun i => (p i).threshold)) (ht : Poly z t) (hb : Poly z b) :
    Poly z (fun i => (ThresholdBLSShamirInstall.machine (P i) (p i) (t i) (b i)).bound) := by
  exact Foundations.ThresholdBLSShamirSetupBudget.install P n t p b hp hn hd ht hb
