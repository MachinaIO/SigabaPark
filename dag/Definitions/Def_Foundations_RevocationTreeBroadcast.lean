import Definitions.Def_Foundations_RevocationTree
import Definitions.Def_Foundations_Cipher

/-!
# Broadcast encryption with a subset-cover header

Boneh–Shoup v0.6, §5.6, construction (5.35), p. 207. Node keys are indexed
by binary prefixes. For fixed setup keys, sample one uniform body key, encrypt
it under each selected node key, then encrypt the message under the body key.
The public header associates node addresses with their wrapped keys. A receiver
uses the first prefix of its own address in the header. The correctness law is
pointwise in the setup keys, so it applies also to independent random setup.
-/

namespace Foundations.RevocationTree

open SigabaNeo

abbrev Word := List Bool
abbrev Header := List (Word × Word)
abbrev Ciphertext := Header × Word

noncomputable def wrap (p : Cipher.Params) (I : Impl Cipher.sig) (keys : Word → Word)
    (k : Word) : List Word → PMF Header
  | [] => PMF.pure []
  | u :: us => (Cipher.enc p I (keys u) k).bind fun c =>
      (wrap p I keys k us).map ((u,c) :: ·)

noncomputable def encrypt (h : ℕ) (f : Leaf h → Bool) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (keys : Word → Word) (m : Word) : PMF Ciphertext :=
  (uniformWord q.keyLen).bind fun k =>
    (wrap p I keys k (cover h f)).bind fun hdr =>
      (Cipher.enc q J k m).map (hdr, ·)

noncomputable def decrypt (address : Word) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (keys : Word → Word) (ct : Ciphertext) : PMF (Option Word) :=
  match ct.1.find? (fun z => decide (z.1 <+: address)) with
  | none => PMF.pure none
  | some (u,c) => (Cipher.dec p I (keys u) c).bind fun k =>
      (Cipher.dec q J k ct.2).map some

theorem wrap_support (p : Cipher.Params) (I : Impl Cipher.sig) (keys : Word → Word)
    (k : Word) (us : List Word) (hdr : Header) (hw : hdr ∈ (wrap p I keys k us).support) :
    hdr.map Prod.fst = us ∧ ∀ z ∈ hdr, z.2 ∈ (Cipher.enc p I (keys z.1) k).support := by
  induction us generalizing hdr with
  | nil => simp [wrap] at hw; subst hdr; simp
  | cons u us ih =>
    obtain ⟨c,hc,ht⟩ := (PMF.mem_support_bind_iff ..).mp hw
    obtain ⟨tail,htail,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    obtain ⟨hm,he⟩ := ih _ htail
    exact ⟨by simp [hm], fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hc) (he z)⟩

theorem decrypt_supported (p : Cipher.Params) (I : Impl Cipher.sig) (H : Cipher.Correct p I)
    (k m c : Word) (hk : k.length = p.keyLen) (hm : Cipher.IsMsg p m)
    (hc : c ∈ (Cipher.enc p I k m).support) : Cipher.dec p I k c = PMF.pure m := by
  have hs := (PMF.apply_eq_one_iff ..).mp (H k m hk hm)
  apply PMF.ext
  intro v
  by_cases hv : v = m
  · subst v
    have sub : (Cipher.dec p I k c).support ⊆ {m} := fun a ha =>
      hs ▸ (show a ∈ (Cipher.decryptLaw p I k m).support from
        (PMF.mem_support_bind_iff ..).mpr ⟨c,hc,ha⟩)
    have eq := Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨(Cipher.dec p I k c).support_nonempty, sub⟩
    simp [((PMF.apply_eq_one_iff ..).mpr eq)]
  · have hv' : v ∉ (Cipher.dec p I k c).support := by
      intro hvv
      have hx : v ∈ (Cipher.decryptLaw p I k m).support :=
        (PMF.mem_support_bind_iff ..).mpr ⟨c,hc,hvv⟩
      rw [hs] at hx
      exact hv hx
    simp [(PMF.apply_eq_zero_iff _ _).mpr hv', PMF.pure_apply, hv]

end Foundations.RevocationTree
