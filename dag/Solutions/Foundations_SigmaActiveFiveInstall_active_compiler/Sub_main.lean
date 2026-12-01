import Definitions.Def_Foundations_SigmaActiveFiveInstall

open Foundations Foundations.SigmaActiveFiveInstall
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR SchnorrIDR CSM NonceRouteWorkspace
open SigmaActiveFive


theorem solution (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : W) (A : Machine 5) (w : W)
    (v : Parts) (N : ℕ) (valid : W → Prop) (init : valid []) (h : BankLaws v A.time N
      (IDRelayGame.replyLimit I M) (SigmaActiveFiveCap.proc A.time p I sk) valid) :
    ((machine v N (IDRelayGame.replyLimit I M) A (false,[])).runWith (SchnorrID.odir p I vk sk) w {}).map
      (fun r => (r.1,r.2.won)) =
    ((A.runWith (SigmaActiveFiveGame.active p I vk sk) w {}).map fun r => (r.1,r.2.won)) := by
  exact Foundations.SigmaActiveFiveInstall.active p I M vk sk A w v N valid init h
