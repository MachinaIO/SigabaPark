import Definitions.Def_Foundations_FSStatementSimulator

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol ShamirRoot
open FSProgrammedOutputTape FSConversationInstall FiatShamirROMProgramming
open Foundations.FSStatementSimulator

theorem solution  (M : Machine) (N : ℕ) :
    (host M N).cost ≤ 500000*(Carry.onFirstFactor N*M.cost)*
      (500000^2*(GGMHM.KM*(10000*(limit N M.time+1))^2)^3) := by
  classical
  exact FSStatementSimulator.host_cost M N
