import Definitions.Def_Foundations_ThresholdElGamalFull

/-! Threshold GS, §§22.3.5–22.3.6. The same combiner accepts shares validated
by a DDH predicate or by a noninteractive proof verifier. Honest shares pass
by completeness. Two inconsistent unblamed outputs expose an accepting proof
of an incorrect share. Ciphertext validation is common to both runs. -/
namespace Foundations.ThresholdGSValidation
open Cslib.Crypto.Protocols.SecretSharing Foundations.ThresholdElGamalFull
variable {q N : ℕ} [Fact q.Prime] {G Msg Proof : Type} [CommGroup G]
variable (p : Shamir.Params (ZMod q) (Fin N))

abbrev Report (G Proof : Type) := Option (G × Proof)

def valid (verify : G → G → G → Proof → Bool) (u v : G) : Report G Proof → Bool
  | none => false
  | some (w,π) => verify u v w π

def bad (verify : G → G → G → Proof → Bool) (u : Fin N → G) (v : G)
    (J : Finset (Fin N)) (w : J → Report G Proof) :=
  (Finset.univ : Finset J).filter fun (i : J) => !(valid verify (u i) v (w i))

noncomputable def combine (verify : G → G → G → Proof → Bool) (ctOK : Bool) (u : Fin N → G)
    (v : G) (dec : G → Msg) (J : Finset (Fin N)) (w : J → Report G Proof) :
    Sum (Finset J) (Option Msg) :=
  if !ctOK then .inr none else if (bad verify u v J w).Nonempty then .inl (bad verify u v J w)
  else .inr (some (dec (interpolateGroup (fun j : J => p.point j) 0
    (fun j => ((w j).map Prod.fst).getD 1))))

theorem accurate (verify : G → G → G → Proof → Bool) (ctOK : Bool)
    (u : Fin N → G) (v : G) (dec : G → Msg) (J : Finset (Fin N)) (w : J → Report G Proof) (B : Finset J)
    (hb : combine p verify ctOK u v dec J w = .inl B) (i : J) (hi : i ∈ B) :
    ctOK = true ∧ valid verify (u i) v (w i) = false := by
  unfold combine at hb
  split at hb
  · contradiction
  · rename_i hc
    split at hb
    · cases hb
      simpa [bad] using And.intro (by simpa using hc : ctOK=true) hi
    · contradiction

def certified (verify : G → G → G → Proof → Bool) (g v : G) (sk : Fin N → ZMod q)
    (J : Finset (Fin N)) (w : J → Report G Proof) : Prop :=
  ∀ (j : J) (z : G) (π : Proof), w j = some (z,π) →
    verify (power g (sk j)) v z π = true → z = power v (sk j)

def regular (ctOK : Bool) (dec : G → Msg) (v : G) (a : ZMod q) : Option Msg :=
  if ctOK then some (dec (power v a)) else none

theorem agrees (verify : G → G → G → Proof → Bool) (ctOK : Bool) (g v : G) (hv : v^q=1)
    (a : ZMod q) (r : Shamir.Randomness p) (dec : G → Msg) (J : Finset (Fin N)) (hj : p.threshold<J.card)
    (w : J → Report G Proof) (result : Option Msg)
    (hc : certified verify g v (Shamir.share p r a) J w)
    (hr : combine p verify ctOK (fun i => power g (Shamir.share p r a i)) v dec J w = .inr result) :
    result = regular ctOK dec v a := by
  classical
  let sk := Shamir.share p r a
  unfold combine at hr
  split at hr
  · cases hr; cases ctOK <;> simp_all [regular]
  · rename_i hct
    have ct : ctOK=true := by simpa using hct
    split at hr
    · contradiction
    · rename_i emptyB
      cases hr
      have he (j : J) : ((w j).map Prod.fst).getD 1 = power v (sk j) := by
        have hn : j ∉ bad verify (fun i => power g (sk i)) v J w := fun hj => emptyB ⟨j,hj⟩
        have hval : valid verify (power g (sk j)) v (w j)=true := by simpa [bad] using hn
        cases h : w j with
        | none => simp [h,valid] at hval
        | some z => exact hc j z.1 z.2 h (by simpa [h,valid] using hval)
      let f := Shamir.Polynomial.sharingPolynomial a (Shamir.Polynomial.tailPolynomial p.threshold r)
      have hdeg := Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ a p.threshold r
      have it := interpolateGroup_eval (fun j : J => p.point j) (p.point_injective.comp Subtype.val_injective)
        0 v hv f (hdeg.trans_le (by simp only [Fintype.card_coe];exact_mod_cast hj))
      simp only [funext he,regular,ct,ite_true]
      change some (dec (interpolateGroup _ 0 (fun j : J => power v (f.eval (p.point j))))) = _
      rw [it]
      simp [f]

theorem inconsistency_witness (verify : G → G → G → Proof → Bool) (ctOK : Bool) (g v : G) (hv : v^q=1)
    (a : ZMod q) (r : Shamir.Randomness p) (dec : G → Msg)
    (J K : Finset (Fin N)) (hj : p.threshold<J.card) (hk : p.threshold<K.card)
    (w : J → Report G Proof) (z : K → Report G Proof) (m m' : Option Msg)
    (hw : combine p verify ctOK (fun i => power g (Shamir.share p r a i)) v dec J w = .inr m)
    (hz : combine p verify ctOK (fun i => power g (Shamir.share p r a i)) v dec K z = .inr m')
    (hne : m ≠ m') :
    (∃ (j : J) (y : G) (π : Proof), w j=some (y,π) ∧ verify (power g (Shamir.share p r a j)) v y π=true ∧
      y ≠ power v (Shamir.share p r a j)) ∨
    (∃ (j : K) (y : G) (π : Proof), z j=some (y,π) ∧ verify (power g (Shamir.share p r a j)) v y π=true ∧
      y ≠ power v (Shamir.share p r a j)) := by
  classical
  by_contra! h
  exact hne ((agrees p verify ctOK g v hv a r dec J hj w m h.1 hw).trans
    (agrees p verify ctOK g v hv a r dec K hk z m' h.2 hz).symm)

def dh (g u v z : G) := ∃ b : ZMod q, u = power g b ∧ z = power v b

theorem true_share (g v : G) (hg : Function.Injective (power (q := q) g)) (b : ZMod q) (z : G) :
    dh (q := q) g (power g b) v z ↔ z=power v b := by
  constructor
  · rintro ⟨c,he,hz⟩
    exact (hg he).symm ▸ hz
  · exact fun he => ⟨b,rfl,he⟩

theorem honest_unblamed (g : G) (honestProof : G → G → G → Proof → Prop) (verify : G → G → G → Proof → Bool)
    (complete : ∀ (u v z : G) (π : Proof), dh (q := q) g u v z → honestProof u v z π →
      verify u v z π=true) (ctOK : Bool) (sk : Fin N → ZMod q) (v : G) (dec : G → Msg)
    (J : Finset (Fin N)) (w : J → Report G Proof) (B : Finset J) (i : J) (π : Proof)
    (hw : w i=some (power v (sk i),π)) (hh : honestProof (power g (sk i)) v (power v (sk i)) π)
    (hb : combine p verify ctOK (fun j => power g (sk j)) v dec J w = .inl B) : i ∉ B := by
  intro hi
  have h := (accurate p verify ctOK _ v dec J w B hb i hi).2
  have he := complete _ _ _ π ⟨sk i,rfl,rfl⟩ hh
  simp [hw,valid,he] at h

theorem inconsistent_false_dh (verify : G → G → G → Proof → Bool) (ctOK : Bool)
    (g v : G) (hg : Function.Injective (power (q := q) g)) (hv : v^q=1)
    (a : ZMod q) (r : Shamir.Randomness p) (dec : G → Msg)
    (J K : Finset (Fin N)) (hj : p.threshold<J.card) (hk : p.threshold<K.card)
    (w : J → Report G Proof) (z : K → Report G Proof) (m m' : Option Msg)
    (hw : combine p verify ctOK (fun i => power g (Shamir.share p r a i)) v dec J w = .inr m)
    (hz : combine p verify ctOK (fun i => power g (Shamir.share p r a i)) v dec K z = .inr m')
    (hne : m ≠ m') :
    ∃ (i : Fin N) (y : G) (π : Proof), let u := power g (Shamir.share p r a i)
      verify u v y π=true ∧ ¬dh (q := q) g u v y := by
  rcases inconsistency_witness p verify ctOK g v hv a r dec J K hj hk w z m m' hw hz hne with
    ⟨j,y,π,_,ha,hy⟩ | ⟨j,y,π,_,ha,hy⟩ <;>
    exact ⟨j.val,y,π,ha,fun h => hy ((true_share g v hg _ y).mp h)⟩

end Foundations.ThresholdGSValidation
