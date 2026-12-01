import Definitions.Def_Foundations_ThresholdBLSAccountRelayBudget

open Foundations Foundations.ThresholdBLSAccountRelayBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MerkleBounds CSM MRoutine EtMR NonceRouteWorkspace
open ThresholdBLSAccountPorts ThresholdBLSAccountMachine GGMHM GlueP ElGamalM
open ThresholdBLSBudgetRules ThresholdBLSAccountWires Cascade.PacketRoute Yao.PrepWriter
variable {ι : Type} {z : ι → ℕ}

theorem solution (I E : ι → Machine) (A : ι → Machine 2) (N L : ι → ℕ)
    (hi : Poly z (fun i => (I i).cost)) (he : Poly z (fun i => (E i).cost))
    (ha : Poly z (fun i => (A i).cost)) (hn : Poly z N) (hl : Poly z L) :
    Poly z (fun i => (ThresholdBLSAccountMachine.machine (I i) (E i) (A i) (N i) (L i)).cost) := by
  exact Foundations.ThresholdBLSAccountRelayBudget.uniform I E A N L hi he ha hn hl
