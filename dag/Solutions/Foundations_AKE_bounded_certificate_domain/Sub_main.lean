import Definitions.Def_Foundations_AKEMessageDomains

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog AKEPartner AKEOneFlows AKEOnlineTickets
open AKEMessageDomains

theorem solution (a : Signature.Params) (u : Public) (I E V : ℕ)
    (hi : u.id.length≤I) (he : u.ek.length≤E) (hv : u.vk.length≤V)
    (domain : ∀ l≤2*(I+E+V)+3,l∈a.msgLens) : Signature.IsMsg a (payload u) := by
  exact AKEMessageDomains.bounded_certificate a u I E V hi he hv domain
