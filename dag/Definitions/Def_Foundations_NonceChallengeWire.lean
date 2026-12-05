import Definitions.Def_Foundations_NonceChallengeGate
import Definitions.Def_Foundations_NonceChallengePacket

namespace Foundations.NonceChallengeWire
open SigabaNeo SigabaNeo.Tape Turing ElGamalM NonceSealTape

def span (p : NonceCipher.Params) (T : ℕ) := NonceChallengeGate.capacity p T+T+1
noncomputable def pre (p : NonceCipher.Params) (T : ℕ) (key side : Bool) :=
  let N := span p T
  Carry.carry (NonceRoutePacket.duplicateM N) (NonceChallengeGate.machine p T)
    (NonceChallengePacket.machine N key side) (width N)

open Classical in
theorem run_pre (p : NonceCipher.Params) (T : ℕ) (key side : Bool) (used : List W) (q : W)
    (hq : q.length ≤ T) (ht : used.length ≤ T) (hn : ∀ w ∈ used,w.length=p.nonceLen) :
    (pre p T key side).run (encodeTuple [encodeTuple used,q]) =
      (NonceChallengePacket.machine (span p T) key side).run (encodeTuple [
        if used.length<T ∧ NonceQueryAdmission.approved p q used then [true] else [],encodeTuple used,q]) := by
  let N := span p T
  have hl : (encodeTuple used).length ≤ NonceChallengeGate.capacity p T :=
    (NonceRouteMachine.storage _ _ hn).le.trans (Nat.mul_le_mul_right _ ht)
  have hs : (encodeTuple used).length ≤ N := by dsimp [N,span]; omega
  have hw : q.length ≤ N := by dsimp [N,span]; omega
  have hh (st w : W) (h₁ : st.length ≤ N) (h₂ : w.length ≤ N) :
      (encodeTuple [encodeTuple [st,w],st,w]).length ≤ width N := by
    simp [GGM.length_encodeTuple',width]; omega
  rw [pre,Carry.run_carry_tuple _ _ _ _ _ _ _ (NonceRoutePacket.duplicate_law N _ _ hs hw)
    (hh _ _ hs hw),NonceChallengeGate.law _ _ _ _ hq ht hn,PMF.pure_bind]

def budget (p : NonceCipher.Params) (T : ℕ) := NonceSealEncrypt.factor (span p T) *
  glueBudget (span p T) * NonceChallengeGate.budget p T

theorem cost (p : NonceCipher.Params) (T : ℕ) (key side : Bool) : (pre p T key side).cost ≤ budget p T := by
  apply (Carry.cost_carry_le ..).trans
  unfold budget Carry.carryFactor NonceSealEncrypt.factor
  rw [Nat.mul_right_comm _ (Carry.onFirstFactor _) (glueBudget _)]
  gcongr
  · exact NonceRoutePacket.duplicate_cost _
  · exact NonceChallengePacket.cost ..
  · exact NonceChallengeGate.cost ..

structure Request where
  host : W
  flag : W
  message : W
  history : List W

def Request.saved (r : Request) := encodeTuple [r.flag,r.message,encodeTuple r.history]

noncomputable def plan (p : NonceCipher.Params) (T : ℕ) (key side : Bool) (used : List W) (q : W) : Request :=
  let no := Request.mk [] [] [] used
  match decodeArgs 3 q with
  | some [l,r,iv] =>
    if used.length<T ∧ NonceCipher.IsMsg p l ∧ l.length=r.length ∧ iv.length=p.nonceLen ∧ iv ∉ used then
      ⟨if key then iv else encodeTuple [l,r], [true], if side then r else l, iv::used⟩
    else no
  | _ => no

theorem law (p : NonceCipher.Params) (T : ℕ) (key side : Bool) (used : List W) (q : W)
    (hq : q.length ≤ T) (ht : used.length ≤ T) (hn : ∀ w ∈ used,w.length=p.nonceLen) :
    (pre p T key side).run (encodeTuple [encodeTuple used,q]) =
      PMF.pure (encodeTuple [(plan p T key side used q).host,(plan p T key side used q).saved]) := by
  classical
  let N := span p T
  have hl : (encodeTuple used).length ≤ NonceChallengeGate.capacity p T :=
    (NonceRouteMachine.storage _ _ hn).le.trans (Nat.mul_le_mul_right _ ht)
  have hs : (encodeTuple used).length ≤ N := by dsimp [N,span]; omega
  have hw : q.length ≤ N := by dsimp [N,span]; omega
  rw [run_pre _ _ _ _ _ _ hq ht hn]
  by_cases h : used.length<T ∧ NonceQueryAdmission.approved p q used
  · obtain ⟨l,r,iv,eq,hm,e,hi,hf⟩ := h.2
    rw [if_pos h,eq]
    have eqd : decodeArgs 3 (encodeTuple [l,r,iv]) = some [l,r,iv] := CPACipher.decodeArgs_encodeTuple [l,r,iv]
    simp only [plan,eqd,h.1,hm,e,hi,hf,not_false_eq_true,and_self,ite_true,Request.saved]
    rw [eq] at hw
    simp [GGM.length_encodeTuple'] at hw
    simpa only [SigabaNeo.Tape.Prog.encodeTuple_cons] using NonceChallengePacket.admitted N key side (encodeTuple used) l r iv hs (by omega) (by omega) (by omega)
  · rw [if_neg h,NonceChallengePacket.rejected _ _ _ _ _ hs hw]
    unfold plan
    split
    next l r iv el =>
      have eq := (EtM.decodeArgs_some el).2
      have hg : ¬ (used.length<T ∧ NonceCipher.IsMsg p l ∧ l.length=r.length ∧ iv.length=p.nonceLen ∧ iv ∉ used) := by
        rintro ⟨hr,hg⟩
        exact h ⟨hr,l,r,iv,eq.symm,hg⟩
      simp [hg,Request.saved]
    next => rfl

end Foundations.NonceChallengeWire
