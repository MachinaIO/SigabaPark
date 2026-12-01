import Definitions.Def_Foundations_FSMixedWidthProof

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol FSConversationInstall FSProgrammedOutputTape
open Yao.PrepWriter Cascade.PacketRoute GlueP GGMHM ShamirRoot
open FSStatementSimulator (host limit)
open FiatShamirROMProgramming
open ElGamalM
open Foundations.FSMixedWidthProof

theorem solution  (M : Machine) (n h N : ℕ) :
    (host (sample M n h) N).cost≤hostBound M.cost n h N := by
  classical
  exact FSMixedWidthProof.price M n h N
