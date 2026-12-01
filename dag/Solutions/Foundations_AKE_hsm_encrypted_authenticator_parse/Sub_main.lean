import Definitions.Def_Foundations_AKEHSMExchange

open Foundations
open SigabaNeo Cslib AKEPartner AKEOneFlows AKEWireCheck AKETwoExchange AKETwoSessions
open AKEHSMPrequery (signWord)
open AKEHSMExchange

theorem solution (u : AKETwoExchange.User) (sig : W) : parseAuth (authWord u sig)=some (sig,u) := by
  exact AKEHSMExchange.certificate_wire u sig
