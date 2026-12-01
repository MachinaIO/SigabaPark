import Definitions.Def_Foundations_SigChallengeIDPublicMachine

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine GlueP GGMHM ElGamalM EtMR
open SigChallengeIDControlPorts (W)
open MultiTapeTM (frame)
open ThresholdSetupPacket (table)
open SigChallengeIDPublicMachine

theorem solution {U : Type} (O : Fin 1 × W → StateT U PMF W) (M : Machine) (pw : W)
    (skip V L : ℕ) (A : Machine 2) (x : W) (u : U) (hx : x.length≤V) :
    (machine M pw skip V L A).runWith O x u=A.runWith (channels O M (installed pw skip V x) L) x u := by
  exact SigChallengeIDPublicMachine.run O M pw skip V L A x u hx
