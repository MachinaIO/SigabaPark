import Definitions.Def_Foundations_AKEHSMDriver

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEWireCheck AKETwoSessions AKEHSMExchange
open AKEHSMDriver

theorem Foundations.AKE.ake_three_four_hsm_access (g : Config) (v : Protocol) (error id msg : W) (s : Host) (u : Account)
    (registered : find s.base id=some u) (pf : Partner) (ideal : Bool) (rs : List Record) :
    deliver (driver g v error) pf (uniformWord g.keyLen) hsm ideal (6,encodeTuple [id,msg]) (s,rs)=
      (Signature.sign g.s g.S u.signing msg).map fun z =>
        (z,{s with base:={s.base with ticks:=s.base.ticks+1},accesses:=⟨id,s.base.ticks+1,msg⟩::s.accesses},rs) := by
  exact AKEHSMDriver.access g v error id msg s u registered pf ideal rs
