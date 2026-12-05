import Definitions.Def_Foundations_NonceRoutePrepare
import Definitions.Def_Foundations_NonceRouteSign

namespace Foundations.NonceRoutePrivacy
open SigabaNeo SigabaNeo.Tape Turing ElGamalM NonceSealTape

theorem privacy_fields (p : AEAD.Params) (q : W) (used : List W) :
    NonceRouteCheck.allowed p true q used ↔ ∃ l r d iv : W, q=encodeTuple [l,r,d,iv] ∧
      AEAD.IsMsg p l ∧ AEAD.IsMsg p r ∧ l.length=r.length ∧ AEAD.IsAD p d ∧ iv.length=p.nonceLen ∧ iv ∉ used := by
  constructor
  · rintro ⟨m,hm,a,ha,xs,iv,h,rfl,hf⟩
    simp only [List.map_append,List.map_cons,List.map_nil,NonceRouteGrammar.lengths,ite_true] at h
    have hs := congrArg List.length h
    simp at hs
    obtain ⟨l,r,d,rfl⟩ : ∃ l r d, xs=[l,r,d] := by
      cases xs with
      | nil => simp at hs
      | cons l xs =>
        cases xs with
        | nil => simp at hs
        | cons r xs =>
          cases xs with
          | nil => simp at hs
          | cons d xs =>
            cases xs with
            | nil => exact ⟨l,r,d,rfl⟩
            | cons a xs => simp at h
    simp at h
    exact ⟨l,r,d,iv,rfl,by simpa [AEAD.IsMsg,HasLen,h.1] using hm,by simpa [AEAD.IsMsg,HasLen,h.2.1] using hm,h.1.trans h.2.1.symm,by simpa [AEAD.IsAD,HasLen,h.2.2.1] using ha,h.2.2.2,hf⟩
  · rintro ⟨l,r,d,iv,rfl,hl,hr,e,hd,hi,hf⟩
    exact ⟨l.length,hl,d.length,hd,[l,r,d],iv,by simp [NonceRouteGrammar.lengths,e,hi],rfl,hf⟩

def span (p : AEAD.Params) (T : ℕ) := NonceRouteMachine.capacity p T+T+1
noncomputable def pre (p : AEAD.Params) (T : ℕ) :=
  let N := span p T
  Carry.carry (NonceRoutePacket.duplicateM N) (NonceRouteMachine.machine p true T)
    (NonceRoutePrepare.machine N) (width N)

open Classical in
theorem run_pre (p : AEAD.Params) (T : ℕ) (used : List W) (q : W)
    (hq : q.length ≤ T) (ht : used.length ≤ T) (hn : ∀ w ∈ used,w.length=p.nonceLen) :
    (pre p T).run (encodeTuple [encodeTuple used,q]) =
      (NonceRoutePrepare.machine (span p T)).run (encodeTuple [
        if used.length<T ∧ NonceRouteCheck.allowed p true q used then [true] else [],encodeTuple used,q]) := by
  let N := span p T
  have hl : (encodeTuple used).length ≤ NonceRouteMachine.capacity p T :=
    (NonceRouteMachine.storage _ _ hn).le.trans (Nat.mul_le_mul_right _ ht)
  have hs : (encodeTuple used).length ≤ N := by dsimp [N,span]; omega
  have hw : q.length ≤ N := by dsimp [N,span]; omega
  have hh (st w : W) (h₁ : st.length ≤ N) (h₂ : w.length ≤ N) :
      (encodeTuple [encodeTuple [st,w],st,w]).length ≤ width N := by
    simp [GGM.length_encodeTuple',width]; omega
  rw [pre,Carry.run_carry_tuple _ _ _ _ _ _ _ (NonceRoutePacket.duplicate_law N _ _ hs hw)
    (hh _ _ hs hw),NonceRouteMachine.law _ _ _ _ _ hq ht hn,PMF.pure_bind]

def budget (p : AEAD.Params) (T : ℕ) := NonceSealEncrypt.factor (span p T) *
  glueBudget (span p T) * NonceRouteCost.budget p true T

theorem cost (p : AEAD.Params) (T : ℕ) : (pre p T).cost ≤ budget p T := by
  apply (Carry.cost_carry_le ..).trans
  unfold budget Carry.carryFactor NonceSealEncrypt.factor
  rw [Nat.mul_right_comm _ (Carry.onFirstFactor _) (glueBudget _)]
  gcongr
  · exact NonceRoutePacket.duplicate_cost _
  · exact NonceRoutePrepare.cost _
  · exact NonceRouteCost.cost ..

end Foundations.NonceRoutePrivacy
