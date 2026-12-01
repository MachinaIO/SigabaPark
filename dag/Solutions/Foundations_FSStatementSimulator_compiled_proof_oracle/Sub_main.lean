import Definitions.Def_Foundations_FSStatementSimulator

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol ShamirRoot
open FSProgrammedOutputTape FSConversationInstall FiatShamirROMProgramming
open Foundations.FSStatementSimulator

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (Y N : ℕ) (y : R.Y)
    (hy : (R.encY y).length=Y) (s : ROM.State) (hi : (input (R.encY y) s).length≤N) :
    (host (sample I (SigmaProtocol.paramsWord R p) Y p.chalLen) N).run (input (R.encY y) s) =
      (simulated p I y s (R.encY y)).map packed := by
  classical
  exact FSStatementSimulator.law p I Y N y hy s hi
