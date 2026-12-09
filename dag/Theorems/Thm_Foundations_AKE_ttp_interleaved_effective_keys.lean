import Definitions.Def_Foundations_AKEOnlinePartnerKeys

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineClassifier
open AKEOnlinePartnerKeys

theorem Foundations.AKE.ttp_interleaved_effective_keys (K : PMF W) (v : View) (e : Exposure) (rs inter : List Record)
    (i l : Finish) (a b : Claim) (j now : ℕ) (key : W)
    (ai : agrees a i) (bl : agrees b l) (roles : b.right=(!a.right)) (users : b.user=a.peer) (peers : b.peer=a.user)
    (ac : a.peer∉v.corrupt) (bc : b.peer∉v.corrupt) (registered : i.peer∈e.honest)
    (left : v.issued.entries.lookup a.key=some j) (right : v.issued.entries.lookup b.key=some j)
    (first : v.available.lookup (j,!a.right,a.peer,a.user)=none)
    (unused : linked rs i.sid=false) (distinct : ∀ t∈inter,t.inst.sid≠i.sid)
    (free : ∀ t∈inter,t.cls≠connected i.sid) :
    let v' := close v i.sid a
    let r : Record := ⟨i,v'.result,some key⟩
    effective K static e rs i now v'.result=K.map some ∧
    effective K static e (inter++r::rs) l now (close v' l.sid b).result=PMF.pure (some key) := by
  exact AKEOnlinePartnerKeys.paired_keys K v e rs inter i l a b j now key ai bl roles users peers ac bc registered left right first unused distinct free
