import Definitions.Def_Foundations_Signcryption
import Mathlib.Tactic

/-! # Encrypt-then-sign and sign-then-encrypt with bound identities

Boneh–Shoup §13.7.3, Theorems 13.8–13.9, pp. 556–560. The sender identity
is encryption associated data and the recipient identity is signed. The
algorithms below fix the participating users' keys. Encryption and signing
retain their randomness. Decryption and verification are deterministic. -/
namespace Foundations.IdentitySigncryption

variable {I M C S : Type}
noncomputable def keys {EP ES VP VS : Type} (genE : PMF (EP × ES)) (genS : PMF (VP × VS)) :=
  genE.bind fun e => genS.map fun s => ((e.1,s.1),(e.2,s.2))

noncomputable def ets (enc : M → I → PMF C) (sign : C × I → PMF S)
    (sender recipient : I) (m : M) := (enc m sender).bind fun c =>
  (sign (c,recipient)).map (c,·)

def openEts (dec : C → I → Option M) (verify : C × I → S → Bool)
    (sender recipient : I) (ct : C × S) :=
  if verify (ct.1,recipient) ct.2 then dec ct.1 sender else none

noncomputable def ste (enc : M × S → I → PMF C) (sign : M × I → PMF S)
    (sender recipient : I) (m : M) :=
  (sign (m,recipient)).bind fun sig => enc (m,sig) sender

def openSte (dec : C → I → Option (M × S)) (verify : M × I → S → Bool)
    (sender recipient : I) (ct : C) : Option M := do
  let (m,sig) ← dec ct sender
  if verify (m,recipient) sig then some m else none

theorem ets_correct (enc : M → I → PMF C) (sign : C × I → PMF S)
    (dec : C → I → Option M) (verify : C × I → S → Bool)
    (s r : I) (m : M) (he : ∀ c ∈ (enc m s).support, dec c s = some m)
    (hs : ∀ c sig, sig ∈ (sign (c,r)).support → verify (c,r) sig = true)
    (ct : C × S) (hct : ct ∈ (ets enc sign s r m).support) : openEts dec verify s r ct = some m := by
  obtain ⟨c,hc,hh⟩ := (PMF.mem_support_bind_iff ..).mp hct
  obtain ⟨sig,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh
  simp [openEts,hs c sig hv,he c hc]

theorem ste_correct (enc : M × S → I → PMF C) (sign : M × I → PMF S)
    (dec : C → I → Option (M × S)) (verify : M × I → S → Bool)
    (s r : I) (m : M) (he : ∀ sig c, c ∈ (enc (m,sig) s).support → dec c s = some (m,sig))
    (hs : ∀ sig ∈ (sign (m,r)).support, verify (m,r) sig = true)
    (ct : C) (hct : ct ∈ (ste enc sign s r m).support) : openSte dec verify s r ct = some m := by
  obtain ⟨sig,hv,hc⟩ := (PMF.mem_support_bind_iff ..).mp hct
  simp [openSte,he sig ct hc,hs sig hv]

/-- The confidentiality hop in EtS excludes every wrapped use of a challenge
ciphertext. A new accepting wrapping gives a strong signature forgery even
when the ciphertext itself appeared before. -/
theorem ets_strong (dec : C → I → Option M) (verify : C × I → S → Bool)
    (s r : I) (ct : C × S) (signed : List ((C × I) × S))
    (m : M) (ha : openEts dec verify s r ct = some m)
    (fresh : ((ct.1,r),ct.2) ∉ signed) :
    verify (ct.1,r) ct.2 = true ∧ ((ct.1,r),ct.2) ∉ signed := by
  unfold openEts at ha
  split at ha <;> simp_all

/-- In StE a fresh accepted message exposes an ordinary signature forgery,
including its receiver identity. -/
theorem ste_forgery (dec : C → I → Option (M × S)) (verify : M × I → S → Bool)
    (s r : I) (ct : C) (signed : List (M × I)) (m : M)
    (ha : openSte dec verify s r ct = some m) (fresh : (m,r) ∉ signed) :
    ∃ sig, dec ct s = some (m,sig) ∧ verify (m,r) sig = true ∧ (m,r) ∉ signed := by
  cases hd : dec ct s with
  | none => simp [openSte,hd] at ha
  | some a =>
    obtain ⟨v,sig⟩ := a
    cases hv : verify (v,r) sig <;> simp [openSte,hd,hv] at ha
    subst v
    exact ⟨sig,rfl,hv,fresh⟩

end Foundations.IdentitySigncryption
