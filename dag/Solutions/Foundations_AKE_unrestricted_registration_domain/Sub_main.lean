import Definitions.Def_Foundations_AKERegistrationDomains

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains
open AKERegistrationDomains

theorem solution (g : Config) (T : ℕ) (cover : Covers g.a.msgLens (certBound g T))
    (q id ek vk : W) (bounded : q.length≤T) (read : decodeArgs 3 q=some [id,ek,vk]) :
    Signature.IsMsg g.a (payload ⟨id,ek,vk⟩) := by
  exact AKERegistrationDomains.corrupt g T cover q id ek vk bounded read
