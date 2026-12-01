import Definitions.Def_Foundations_AKETwoSessions

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKETwoExchange AKEWireCheck
open AKETwoSessions

theorem solution (g : Config) (pf : Partner) (ideal : Bool) (s : Store) (rs : List Record) (id : W)
    (u : Account) (registered : find s id=some u) :
    deliver (driver g) pf (uniformWord g.keyLen) pfs ideal (5,id) (s,rs)=
      PMF.pure (u.signing,{s with ticks:=s.ticks+1,exposed:=id::s.exposed},rs) := by
  exact AKETwoSessions.leak g pf ideal s rs id u registered
