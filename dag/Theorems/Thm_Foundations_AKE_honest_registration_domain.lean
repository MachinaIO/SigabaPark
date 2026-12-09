import Definitions.Def_Foundations_AKERegistrationDomains

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains
open AKERegistrationDomains

theorem Foundations.AKE.honest_registration_domain (g : Config) (T : ℕ) (cover : Covers g.a.msgLens (certBound g T))
    (id : W) (bound : id.length≤T) (ek vk : W × W)
    (he : ek∈(PKE.keyGen g.e g.E).support) (hv : vk∈(Signature.keyGen g.s g.S).support) :
    Signature.IsMsg g.a (payload ⟨id,ek.1,vk.1⟩) := by
  sorry
