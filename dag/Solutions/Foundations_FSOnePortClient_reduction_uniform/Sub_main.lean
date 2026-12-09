import Definitions.Def_Foundations_FSOnePortClient

open Foundations
open SigabaNeo Cslib Turing ROM SigmaProtocol FSAdaptiveHybrid FSOneShotTest FSHVZKPackets
open CSM MRoutine EtMR ElGamalM NonceRouteWorkspace
open Foundations.FSOnePortClient

theorem solution (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (K : Parts) (A : Machine 2) (ok : Laws R p I h K A.time) (b : Bool) (x : Word) :
    (machine K A).runWith (chvzkOracle R p I b) x false =
    (A.runWith (FSHVZKDispatch.service R p I h b) x (empty,false)).map (fun r => (r.1,r.2.2)) := by
  apply FSOnePortClient.run <;> assumption
