import Definitions.Def_Foundations_ThresholdBLSPrivateCost

open Foundations
open Foundations.ThresholdBLSPrivateCost
open SigabaNeo SigabaNeo.Tape.Prog MerkleBounds CSM MRoutine EtMR NonceRouteWorkspace
open ThresholdGSPrivatePorts (W Procs cap space mc headM fitH fitT fitI)
open ThresholdGSPrivateCost (scale head_cost)
open ThresholdBLSPrivatePorts ThresholdBLSPrivateMachine GGMHM GlueP ElGamalM

theorem solution : ∃ K d : ℕ,∀ i : Inputs,(machine i.I i.P i.A i.N i.L).cost≤K*(size i+1)^d := by
  apply Foundations.ThresholdBLSPrivateCost.uniform <;> assumption
