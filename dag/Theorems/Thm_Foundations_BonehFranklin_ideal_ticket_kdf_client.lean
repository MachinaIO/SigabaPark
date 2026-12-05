import Definitions.Def_Foundations_BonehFranklinTicketExperiment

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.TicketExperiment
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open BonehBoyen.DBDHWrapper (fields)

theorem Foundations.BonehFranklin.ideal_ticket_kdf_client (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (H k : ℕ) (params : C.kdfParams=KDFHybrid.params P H k) :
    game P p C b A true=keyGame P p C b A H k false := by sorry
