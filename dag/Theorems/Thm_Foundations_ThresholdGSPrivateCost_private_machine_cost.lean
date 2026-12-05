import Definitions.Def_Foundations_ThresholdGSPrivateCost

open Foundations
open Foundations.ThresholdGSPrivateCost
open SigabaNeo SigabaNeo.Tape.Prog MerkleBounds CSM MRoutine EtMR NonceRouteWorkspace
open ThresholdGSPrivatePorts ThresholdGSPrivateMachine GGMHM GlueP ElGamalM
open Foundations.ThresholdGSPrivateCost

theorem Foundations.ThresholdGSPrivateCost.private_machine_cost : ∃ K d : ℕ,∀ i : Foundations.ThresholdGSPrivateCost.Inputs,(machine i.I i.P i.A i.N i.L).cost≤K*(Foundations.ThresholdGSPrivateCost.size i+1)^d := by
  sorry
