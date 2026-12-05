import Definitions.Def_Foundations_MAC
import Definitions.Def_Foundations_Cipher
import Definitions.Def_Foundations_AKEPartner
import Definitions.Def_Foundations_Impl_ElGamal

/-! # OnlineTTP tickets and the shared-key agreement law
Boneh–Shoup, Fig. 21.17, pp. 914–916. Independent encryptions and MACs
protect a single sampled session key for the two registered recipients.
-/
namespace Foundations.AKEOnlineTickets
open SigabaNeo Cslib AKEPartner
structure Scheme where
  cipher : Cipher.Params
  E : Impl Cipher.sig
  mac : MAC.Params
  M : Impl MAC.sig
  keyLen : ℕ

structure Keys where
  enc : W
  auth : W

structure Ticket where
  cipher : W
  tag : W

def message (peer rP rQ c : W) := encodeTuple [peer,rP,rQ,c]
def binding (p q rP rQ : W) := encodeTuple [p,q,rP,rQ]

noncomputable def issue (g : Scheme) (u : Keys) (k peer rP rQ : W) : PMF Ticket :=
  (Cipher.enc g.cipher g.E u.enc k).bind fun c =>
    (MAC.sign g.mac g.M u.auth (message peer rP rQ c)).map fun t => ⟨c,t⟩

noncomputable def read (g : Scheme) (u : Keys) (peer rP rQ : W) (t : Ticket) : PMF (Option W) :=
  (MAC.accepts g.mac g.M u.auth (message peer rP rQ t.cipher) t.tag).bind fun ok =>
    if ok then (Cipher.dec g.cipher g.E u.enc t.cipher).map fun raw =>
      if raw.length=g.keyLen then some raw else none
    else PMF.pure none

noncomputable def distribute (g : Scheme) (p q : W) (u v : Keys) (rP rQ : W) :=
  (uniformWord g.keyLen).bind fun k =>
    (issue g v k p rP rQ).bind fun tq => (issue g u k q rP rQ).map fun tp => (k,tq,tp)

def admissible (g : Scheme) (u : Keys) (peer rP rQ : W) :=
  u.enc.length=g.cipher.keyLen ∧ u.auth.length=g.mac.keyLen ∧
  ∀ k, k.length=g.keyLen → Cipher.IsMsg g.cipher k ∧
    ∀ c∈(Cipher.enc g.cipher g.E u.enc k).support, MAC.IsMsg g.mac (message peer rP rQ c)

private theorem certain {α : Type} (μ : PMF α) (x : α) (hx : ∀ y∈μ.support,y=x) :
    μ=PMF.pure x := ElGamal.eq_pure_of_apply_eq_one ((PMF.apply_eq_one_iff ..).mpr
      (Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨μ.support_nonempty,hx⟩))

theorem ticket (g : Scheme) (u : Keys) (k peer rP rQ : W) (t : Ticket)
    (he : Cipher.Correct g.cipher g.E) (hm : MAC.Correct g.mac g.M)
    (ad : admissible g u peer rP rQ) (hk : k.length=g.keyLen)
    (ht : t∈(issue g u k peer rP rQ).support) :
    read g u peer rP rQ t=PMF.pure (some k) := by
  obtain ⟨c,hc,h⟩ := (PMF.mem_support_bind_iff ..).mp ht
  obtain ⟨tag,htag,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  obtain ⟨msg,macMsg⟩ := ad.2.2 k hk
  have dec : Cipher.dec g.cipher g.E u.enc c=PMF.pure k := by
    apply certain
    intro y hy
    have h : y∈(Cipher.decryptLaw g.cipher g.E u.enc k).support := (PMF.mem_support_bind_iff ..).mpr ⟨c,hc,hy⟩
    rwa [(PMF.apply_eq_one_iff ..).mp (he u.enc k ad.1 msg),Set.mem_singleton_iff] at h
  have ok : MAC.accepts g.mac g.M u.auth (message peer rP rQ c) tag=PMF.pure true := by
    apply certain
    intro b hb
    have h : b∈(MAC.honestLaw g.mac g.M u.auth (message peer rP rQ c)).support :=
      (PMF.mem_support_bind_iff ..).mpr ⟨tag,htag,hb⟩
    rwa [(PMF.apply_eq_one_iff ..).mp (hm u.auth _ ad.2.1 (macMsg c hc)),Set.mem_singleton_iff] at h
  simp [read,ok,dec,hk]

theorem agreement (g : Scheme) (p q : W) (u v : Keys) (rP rQ : W)
    (he : Cipher.Correct g.cipher g.E) (hm : MAC.Correct g.mac g.M)
    (hu : admissible g u q rP rQ) (hv : admissible g v p rP rQ) :
    ∀ out ∈ (distribute g p q u v rP rQ).support,
      read g v p rP rQ out.2.1=PMF.pure (some out.1) ∧
      read g u q rP rQ out.2.2=PMF.pure (some out.1) := by
  intro out h
  obtain ⟨k,hk,h⟩ := (PMF.mem_support_bind_iff ..).mp h
  obtain ⟨tq,hq,h⟩ := (PMF.mem_support_bind_iff ..).mp h
  obtain ⟨tp,hp,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  have len := BitString.length_of_mem_support_uniformList hk
  exact ⟨ticket g v k p rP rQ tq he hm hv len hq,ticket g u k q rP rQ tp he hm hu len hp⟩

end Foundations.AKEOnlineTickets
