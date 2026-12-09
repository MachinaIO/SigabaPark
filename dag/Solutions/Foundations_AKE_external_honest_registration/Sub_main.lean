import Definitions.Def_Foundations_AKECAOracle

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains AKERegistrationDomains
open AKECAOracle

theorem solution (g : Config) (A : Machine 7) (cover : Covers g.a.msgLens (certBound g A.time))
    (id : W) (s : State) (log : Journal) (bound : id.length≤A.time) :
    (reg g (Signature.signOracle g.a g.CA none s.authority.2) id (hide s) log).map
        (fun z => (z.1,z.2.1)) = (register g id s).map (fun z => (z.1,hide z.2)) := by
  exact AKECAOracle.honest_register g A cover id s log bound
