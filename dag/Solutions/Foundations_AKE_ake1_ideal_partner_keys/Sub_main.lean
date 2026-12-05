import Definitions.Def_Foundations_AKEOnePartner

open Foundations
open SigabaNeo Cslib AKEPartner AKEOneFlows
open AKEOnePartner

theorem solution (K : PMF W) (e : Exposure) (rs : List Record) (i j : Finish)
    (f : First) (r : Reply) (seen : List Seen) (now : ℕ) (k : W)
    (leftID : f.cert.owner.id=j.peer) (honest : j.peer∈e.honest) (uncorrupt : j.peer∉e.corrupt)
    (comp : compatible i j=true) (available : linked rs j.sid=false)
    :
    let cls := responder e.corrupt f
    let other := initiator (⟨j.sid,flows f r⟩::seen) f r
    effective K static e rs j now cls=K.map some ∧
    effective K static e (⟨j,cls,some k⟩::rs) i now other=PMF.pure (some k) := by
  exact AKEOnePartner.honest_pair K e rs i j f r seen now k leftID honest uncorrupt comp available
