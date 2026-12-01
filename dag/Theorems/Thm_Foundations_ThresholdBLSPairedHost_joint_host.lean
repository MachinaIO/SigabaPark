import Definitions.Def_Foundations_ThresholdBLSPairedHost

open Foundations
open Foundations.ThresholdBLSPairedHost
open SigabaNeo Cslib Turing MRoutine EtMR

theorem Foundations.ThresholdBLSPairedHost.joint_host {U : Type} (O : Fin 2 × W → StateT U PMF W) (A : Machine 2) (L : ℕ) (x : W) (u : U) :
    (machine A L).runWith O x u=A.runWith (host O L) x u := by
  sorry
