import Definitions.Def_Foundations_FSHVZKForward

open Foundations
open SigabaNeo Cslib ROM Turing MultiTapeTM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational
open FSHVZKPackets
open Foundations.FSHVZKForward

theorem solution  (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
    (b : Bool) (w : Word) (s : ROM.State) :
    FSHVZKForward.direct R p I b w s=(stage R p I h true false (0,w) s).bind (exchange R p I b false) := by
  apply FSHVZKForward.law <;> assumption
