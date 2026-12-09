import Definitions.Def_Foundations_AKETwoExchange

open Foundations
open SigabaNeo Cslib AKEPartner AKEOneFlows AKEClockDomains
open AKETwoExchange

theorem solution (g : Config) (A : Machine 7) (cover : One g A.time)
    (avk ask skP skQ : W) (p q : User)
    (hc : Signature.Correct g.a g.CA) (hs : Signature.Correct g.s g.S) (he : PKE.Correct g.e g.E)
    (ka : (avk,ask)∈(Signature.keyGen g.a g.CA).support)
    (goodP : ValidUser g A.time ask skP p) (goodQ : ValidUser g A.time ask skQ q) :
    ∀ flight∈(start g p skP).support, ∀ out∈(answer g avk q skQ flight.1).support,
      ∃ r k, out=some (r,p.id,k) ∧ finish g avk flight.2 flight.1 r=PMF.pure (some (q.id,k)) := by
  exact AKETwoExchange.agreement g A cover avk ask skP skQ p q hc hs he ka goodP goodQ
