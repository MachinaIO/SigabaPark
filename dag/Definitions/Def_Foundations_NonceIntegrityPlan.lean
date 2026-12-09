import Definitions.Def_Foundations_NonceRouteSelect
import Definitions.Def_Foundations_NonceRoutePrivacy

namespace Foundations.NonceIntegrityPlan
open SigabaNeo NonceSealTape

noncomputable def choice (p : AEAD.Params) (T : ℕ) (used : List W) (q : W) : Option (W × W × W) :=
  match decodeArgs 3 q with
  | some [m,d,iv] =>
    if used.length<T ∧ AEAD.IsMsg p m ∧ AEAD.IsAD p d ∧ iv.length=p.nonceLen ∧ iv ∉ used then some (m,d,iv)
    else none
  | _ => none

theorem fields (p : AEAD.Params) (T : ℕ) (used : List W) (q m d iv : W)
    (h : choice p T used q = some (m,d,iv)) :
    q=encodeTuple [m,d,iv] ∧ used.length<T ∧ iv.length=p.nonceLen := by
  unfold choice at h
  split at h
  · rename_i x a n eq
    split at h
    · rename_i hg
      obtain ⟨rfl,rfl,rfl⟩ := (by simpa using h : x=m ∧ a=d ∧ n=iv)
      exact ⟨(EtM.decodeArgs_some eq).2.symm,hg.1,hg.2.2.2.1⟩
    · contradiction
  · contradiction

theorem allowed (p : AEAD.Params) (T : ℕ) (used : List W) (q : W) :
    used.length<T ∧ NonceRouteCheck.allowed p false q used ↔ (choice p T used q).isSome := by
  constructor
  · rintro ⟨room,m,hm,a,ha,xs,iv,h,rfl,hf⟩
    rcases xs with _ | ⟨x, _ | ⟨d, _ | ⟨v,vs⟩⟩⟩ <;> simp [NonceRouteGrammar.lengths] at h
    obtain ⟨hx,hd,hi⟩ := h
    have eq : decodeArgs 3 (encodeTuple [x,d,iv]) = some [x,d,iv] := CPACipher.decodeArgs_encodeTuple [x,d,iv]
    simp [choice,eq,room,AEAD.IsMsg,AEAD.IsAD,HasLen,hx,hd,hi,hm,ha,hf]
  · intro h
    unfold choice at h
    split at h
    · rename_i m d iv eq
      split at h
      · rename_i hg
        exact ⟨hg.1,_,hg.2.1,_,hg.2.2.1,[m,d],iv,by simp [NonceRouteGrammar.lengths,hg.2.2.2.1],
          (EtM.decodeArgs_some eq).2.symm,hg.2.2.2.2⟩
      · contradiction
    · contradiction

noncomputable def pack (p : AEAD.Params) (T : ℕ) :=
  let N := NonceRoutePrivacy.span p T
  Carry.carry (NonceRoutePacket.duplicateM N) (NonceRouteMachine.machine p false T)
    (NonceRouteIntegrityWire.machine N) (width N)

theorem pack_run (p : AEAD.Params) (T : ℕ) (used : List W) (q : W)
    (hq : q.length ≤ T) (ht : used.length ≤ T) (hu : ∀ w ∈ used,w.length=p.nonceLen) :
    (pack p T).run (encodeTuple [encodeTuple used,q]) = PMF.pure (match choice p T used q with
      | some (m,d,iv) => encodeTuple [encodeTuple [m,d,iv,encodeTuple (iv::used)],[true],[]]
      | none => encodeTuple [encodeTuple [[],[],[],[]],[],encodeTuple used]) := by
  classical
  let N := NonceRoutePrivacy.span p T
  have hl : (encodeTuple used).length ≤ NonceRouteMachine.capacity p T :=
    (NonceRouteMachine.storage _ _ hu).le.trans (Nat.mul_le_mul_right _ ht)
  have hs : (encodeTuple used).length ≤ N := by dsimp [N,NonceRoutePrivacy.span]; omega
  have hw : q.length ≤ N := by dsimp [N,NonceRoutePrivacy.span]; omega
  have hh (st w : W) (h₁ : st.length ≤ N) (h₂ : w.length ≤ N) :
      (encodeTuple [encodeTuple [st,w],st,w]).length ≤ width N := by simp [GGM.length_encodeTuple',width]; omega
  rw [pack,Carry.run_carry_tuple _ _ _ _ _ _ _ (NonceRoutePacket.duplicate_law N _ _ hs hw) (hh _ _ hs hw),
    NonceRouteMachine.law _ _ _ _ _ hq ht hu,PMF.pure_bind]
  simp only [allowed]
  cases e : choice p T used q with
  | none => exact NonceRouteIntegrityWire.rejected _ _ _ hs hw
  | some z =>
    obtain ⟨m,d,iv⟩ := z
    obtain ⟨rfl,_,_⟩ := fields _ _ _ _ _ _ _ e
    simp [GGM.length_encodeTuple'] at hw
    exact NonceRouteIntegrityWire.admitted N (encodeTuple used) m d iv hs (by omega) (by omega) (by omega)

def budget (p : AEAD.Params) (T : ℕ) := NonceSealEncrypt.factor (NonceRoutePrivacy.span p T) *
  glueBudget (NonceRoutePrivacy.span p T) * NonceRouteCost.budget p false T

theorem cost (p : AEAD.Params) (T : ℕ) : (pack p T).cost ≤ budget p T := by
  apply (Carry.cost_carry_le ..).trans
  unfold budget Carry.carryFactor NonceSealEncrypt.factor
  rw [Nat.mul_right_comm _ (Carry.onFirstFactor _) (glueBudget _)]
  gcongr
  · exact NonceRoutePacket.duplicate_cost _
  · exact NonceRouteIntegrityWire.cost _
  · exact NonceRouteCost.cost ..

end Foundations.NonceIntegrityPlan
