import Definitions.Def_Foundations_FSHVZKPackets

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational FSAdaptiveHybrid FSOneShotTest
open Foundations.FSHVZKPackets

theorem Foundations.FSHVZKPackets.reduction_uniform (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (b : Bool) (q : Query) (s : ROM.State) (u : Bool) :
    (prepare R p I h q s).bind (exchange R p I b u)=FSHVZKDispatch.service R p I h b q (s,u) := by sorry
