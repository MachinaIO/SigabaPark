import Definitions.Def_Foundations_NonceRoutePrivacy

namespace Foundations.NonceRoutePlan
open SigabaNeo NonceSealTape NonceRoutePrivacy

noncomputable def plan (p : AEAD.Params) (T : ℕ) (used : List W) (q : W) : W × W :=
  let no := ([],encodeTuple [[],[],[],encodeTuple used])
  match decodeArgs 4 q with
  | some [l,r,d,iv] =>
    if used.length<T ∧ AEAD.IsMsg p l ∧ AEAD.IsMsg p r ∧ l.length=r.length ∧ AEAD.IsAD p d ∧
        iv.length=p.nonceLen ∧ iv ∉ used then
      (encodeTuple [l,r,iv],encodeTuple [[true],d,iv,encodeTuple (iv::used)])
    else no
  | _ => no

theorem run (p : AEAD.Params) (T : ℕ) (used : List W) (q : W)
    (hq : q.length ≤ T) (ht : used.length ≤ T) (hn : ∀ w ∈ used,w.length=p.nonceLen) :
    (pre p T).run (encodeTuple [encodeTuple used,q]) =
      PMF.pure (encodeTuple [(plan p T used q).1,(plan p T used q).2]) := by
  classical
  let N := span p T
  have hl : (encodeTuple used).length ≤ NonceRouteMachine.capacity p T :=
    (NonceRouteMachine.storage _ _ hn).le.trans (Nat.mul_le_mul_right _ ht)
  have hs : (encodeTuple used).length ≤ N := by dsimp [N,span]; omega
  have hw : q.length ≤ N := by dsimp [N,span]; omega
  rw [run_pre _ _ _ _ hq ht hn]
  by_cases h : used.length<T ∧ NonceRouteCheck.allowed p true q used
  · obtain ⟨l,r,d,iv,eq,hm,hr,e,had,hi,hf⟩ := (privacy_fields p q used).mp h.2
    rw [if_pos h,eq]
    have eqd : decodeArgs 4 (encodeTuple [l,r,d,iv]) = some [l,r,d,iv] := CPACipher.decodeArgs_encodeTuple [l,r,d,iv]
    have hg := And.intro h.1 (And.intro hm (And.intro hr (And.intro e (And.intro had (And.intro hi hf)))))
    simp only [plan,eqd,h.1,hm,hr,e,had,hi,hf,and_self,ite_true]
    rw [eq] at hw
    simp [GGM.length_encodeTuple'] at hw
    exact NonceRoutePrepare.admitted N (encodeTuple used) l r d iv hs (by omega) (by omega) (by omega) (by omega)
  · rw [if_neg h,NonceRoutePrepare.rejected _ _ _ hs hw]
    unfold plan
    split
    next l r d iv el =>
      have e : encodeTuple [l,r,d,iv] = q := (EtM.decodeArgs_some el).2
      have hg : ¬ (used.length<T ∧ AEAD.IsMsg p l ∧ AEAD.IsMsg p r ∧ l.length=r.length ∧
          AEAD.IsAD p d ∧ iv.length=p.nonceLen ∧ iv ∉ used) := by
        rintro ⟨hr,hg⟩
        exact h ⟨hr,(privacy_fields ..).mpr ⟨_,_,_,_,e.symm,hg⟩⟩
      simp [hg]
    next => rfl

end Foundations.NonceRoutePlan
