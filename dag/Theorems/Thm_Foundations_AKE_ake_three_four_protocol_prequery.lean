import Definitions.Def_Foundations_AKEHSMGameMonitor

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEHSMInstruction AKEHSMExchange
open AKEHSMDriver
open AKEHSMGameMonitor

theorem Foundations.AKE.ake_three_four_protocol_prequery (g : Config) (v : Protocol) (error : W) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) (ε : ENNReal) (strong : AKEHSMPrequery.Strong g.e g.E error ε) :
    (A.runWith (call g v error pf ideal) input (s,{})).toOuterMeasure {r | r.2.2.bad=true} ≤
      (A.time.choose 2 : ℕ)*ε := by
  exact AKEHSMGameMonitor.prequery g v error pf ideal A input s ε strong
