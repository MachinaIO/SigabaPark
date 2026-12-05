import Definitions.Def_Foundations_ThresholdGSFlatRelay

open Foundations
open Foundations.ThresholdGSFlatRelay
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib CSM MRoutine ElGamalM EtMR NonceRouteWorkspace
open Foundations.ThresholdGSFlatRelay

theorem solution {τ : Type} (P : Processors) (A : Machine 2) (L : ℕ) (host : Fin 2 × W → StateT τ PMF W)
    (x : W) (s : τ) : (machine P A L).runWith host x s=A.runWith (oracle P L host) x s := by
  apply Foundations.ThresholdGSFlatRelay.run (P:=P) (A:=A) (L:=L) (host:=host) (x:=x) (s:=s) <;> assumption
