import Definitions.Def_Foundations_FSRealExecution

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedRoutes FSSharedDispatcher FSSharedSpace
open ROMStatefulDriver
open Foundations.FSRealExecution

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (n : ℕ) (A : Machine 2) (w : Word)
    (hc : FSNativeAdmission.Decides R C A.time) (ct : A.time ≤ n) (cm : (I.machine Alg.commit).time ≤ n) (rs : (I.machine Alg.respond).time ≤ n) (pw : (SigmaProtocol.paramsWord R p).length ≤ n)
    (wh : h.outLen ≤ n) :
    (proverGame R p I C h n A).run w=(A.runWith (handler R p I h false) w empty).map Prod.fst := by
  classical
  exact FSRealExecution.complete p I C h n A w hc ct cm rs pw wh
