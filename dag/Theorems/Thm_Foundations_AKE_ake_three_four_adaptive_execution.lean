import Definitions.Def_Foundations_AKEHSMGameMonitor

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEHSMInstruction AKEHSMExchange
open AKEHSMDriver
open AKEHSMGameMonitor

theorem Foundations.AKE.ake_three_four_adaptive_execution (g : Config) (v : Protocol) (error : W) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) :
    A.runWith (deliver (driver g v error) pf (uniformWord g.keyLen) hsm ideal) input s=
      (A.runWith (call g v error pf ideal) input (s,{})).map (fun r => (r.1,r.2.1)) := by
  exact AKEHSMGameMonitor.game g v error pf ideal A input s
