import Definitions.Def_Foundations_AKECAOracle

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains AKERegistrationDomains
open AKECAOracle

theorem solution (g : Config) (A : Machine 7) (cover : Covers g.a.msgLens (certBound g A.time))
    (q : W) (s : State) (log : Journal) (bound : q.length≤A.time) :
    (corruptAt (Signature.signOracle g.a g.CA none s.authority.2) q (hide s) log).map
        (fun z => (z.1,z.2.1)) = (malicious g q s).map (fun z => (z.1,hide z.2)) := by
  exact AKECAOracle.corrupt_register g A cover q s log bound
