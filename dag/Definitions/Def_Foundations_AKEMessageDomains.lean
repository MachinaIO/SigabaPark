import Definitions.Def_Foundations_AKEOneFlows
import Definitions.Def_Foundations_AKEOnlineTickets

/-! # Message domains for an AKE experiment with adversarially chosen identities
The book permits arbitrary bit strings as identities (p. 858). The repository's
concrete primitive parameters permit finite sets of message lengths. At fixed
parameters some well-formed certificate, encrypted identity, and OnlineTTP
authentication messages lie outside the respective primitive games. A bounded
identity family can instead choose adequate primitive lengths explicitly.
-/
namespace Foundations.AKEMessageDomains
open SigabaNeo SigabaNeo.Tape.Prog AKEPartner AKEOneFlows AKEOnlineTickets

def longId (L : Finset ℕ) : W := List.replicate (L.sup id+1) true

theorem certificate (a : Signature.Params) (ek vk : W) :
    ¬Signature.IsMsg a (payload ⟨longId a.msgLens,ek,vk⟩) := by
  intro h
  have b := Finset.le_sup (f:=id) h
  change (payload ⟨longId a.msgLens,ek,vk⟩).length≤a.msgLens.sup id at b
  simp only [payload,longId,encodeTuple_cons,encodeTuple_nil,List.length_append,Turing.MultiTapeTM.length_frame,List.length_replicate,List.length_nil] at b
  omega

theorem encryption (e : PKE.Params) (k : W) :
    ¬PKE.IsMsg e (encodeTuple [k,longId e.msgLens]) := by
  intro h
  have b := Finset.le_sup (f:=id) h
  change (encodeTuple [k,longId e.msgLens]).length≤e.msgLens.sup id at b
  simp only [longId,encodeTuple_cons,encodeTuple_nil,List.length_append,Turing.MultiTapeTM.length_frame,List.length_replicate,List.length_nil] at b
  omega

theorem ticket (p : MAC.Params) (rP rQ c : W) :
    ¬MAC.IsMsg p (message (longId p.msgLens) rP rQ c) := by
  intro h
  have b := Finset.le_sup (f:=id) h
  change (message (longId p.msgLens) rP rQ c).length≤p.msgLens.sup id at b
  simp only [message,longId,encodeTuple_cons,encodeTuple_nil,List.length_append,Turing.MultiTapeTM.length_frame,List.length_replicate,List.length_nil] at b
  omega

theorem bounded_certificate (a : Signature.Params) (u : Public) (I E V : ℕ)
    (hi : u.id.length≤I) (he : u.ek.length≤E) (hv : u.vk.length≤V)
    (domain : ∀ l≤2*(I+E+V)+3,l∈a.msgLens) : Signature.IsMsg a (payload u) := by
  apply domain
  simp [payload,encodeTuple_cons,encodeTuple_nil]
  omega

end Foundations.AKEMessageDomains
