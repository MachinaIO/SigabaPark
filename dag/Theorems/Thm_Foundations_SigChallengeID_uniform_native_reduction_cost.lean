import Definitions.Def_Foundations_SigChallengeIDReductionCost

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MerkleBounds
open GlueP ElGamalM GGMHM
open SigChallengeIDControlPorts (W)
open SigChallengeIDReductionCost

theorem Foundations.SigChallengeID.uniform_native_reduction_cost : Poly Sig.size (fun x => (SigChallengeIDPublicGame.adversary x.p x.q x.J x.n x.A).cost) := by
  sorry
