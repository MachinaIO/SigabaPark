import Definitions.Def_Foundations_FSSharedExecution

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedRoutes FSSharedDispatcher FSSharedSpace
open ROMStatefulDriver
open Foundations.FSSharedExecution

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (n : ℕ) (A : Machine 2) (w : Word)
    (hc : Admission R C A.time) (ct : C.time≤n) (pw : (SigmaProtocol.paramsWord R p).length≤n)
    (hh : p.chalLen≤n) (wh : h.outLen≤n) :
    (simulator R p I C h n A).run w=(A.runWith (handler R p I h true) w empty).map Prod.fst := by
  classical
  exact FSSharedExecution.complete p I C h n A w hc ct pw hh wh
