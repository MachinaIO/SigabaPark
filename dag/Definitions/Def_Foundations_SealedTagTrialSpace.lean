import Definitions.Def_Foundations_SealedTagTrialExchange
import Definitions.Def_Foundations_SealedTagTrialFinish

/-! Bound the reachable private rows and both serialized transcripts for the inliner. -/
namespace Foundations.SealedTagTrialSpace
open SigabaNeo Cslib Tape.Prog
open SealedTagOneSignature (History Row W record wire)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
open SealedTagRecordTape (privateWord)
def rowCap (T R v n t : ℕ) := 8*(T+R+v+n+t+1)
def historyCap (H w : ℕ) := 16*(H+1)*(w+1)
def Safe (H w n : ℕ) (s : History) :=
  s.length≤H ∧ (∀ r∈s,(privateWord r).length≤w) ∧ (∀ r∈s,(wire r).length≤w) ∧
    ∀ r∈s,∀ v∈r.kept,v.2.length≤n
theorem empty (H w n : ℕ) : Safe H w n [] := by simp [Safe]
theorem space (H w n : ℕ) (s : History) (hs : Safe H w n s) : (state s).length≤historyCap H w := by
  have a := SealedTagHistorySearch.room w H s hs.1 hs.2.1
  have b := SealedTagReplayTerminal.public_room w s hs.2.2.1
  have c := Nat.mul_le_mul_right (2*w+1) hs.1
  simp only [state,GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,tally,List.length_replicate]
  change (publicLog s).length≤ s.length*(2*w+1) at b
  unfold historyCap
  nlinarith [hs.1]
theorem added (T R v n t : ℕ) (m tag iv pad : W) (keep : Bool) (hm : m.length≤T)
    (ht : tag.length≤ max R t) (hi : iv.length=v) (hp : pad.length=n) :
    let r := record keep m tag iv pad
    (privateWord r).length≤rowCap T R v n t ∧ (wire r).length≤rowCap T R v n t ∧
      ∀ z∈r.kept,z.2.length≤n := by
  cases keep <;> simp [privateWord,wire,record,rowCap,GGM.length_encodeTuple',OTP.length_xorWord,hi,hp] <;> omega
theorem advance (p : MAC.Params) (H T R v n t j : ℕ) (m a : W) (rs : History) (hm : m.length≤T)
    (hs : Safe H (rowCap T R v n t) n rs) (z : W × History)
    (hz : z∈(SealedTagTrialExchange.result p v n t j R (SealedTagTrialCap.message p H m rs) rs a).support) :
    Safe H (rowCap T R v n t) n z.2 ∧ z.1.length≤rowCap T R v n t := by
  let keep := decide (rs.length=j)
  by_cases full : rs.length=H
  · simp only [SealedTagTrialCap.message,full,ite_true,SealedTagTrialExchange.result,SealedTagSigningGate.outside,
      decide_false,SealedTagTrialReply.outcome,Bool.false_eq_true,ite_false,PMF.mem_support_pure_iff] at hz
    subst z;exact ⟨hs,by simp⟩
  · simp only [SealedTagTrialCap.message,full,ite_false,SealedTagTrialExchange.result] at hz
    by_cases admit : MAC.IsMsg p m
    · simp only [admit,decide_true,SealedTagTrialReply.outcome,ite_true] at hz
      obtain ⟨iv,hi,hr⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨pad,hp,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      have ht : (if keep then a.take R else SealedTagTrialReply.zeroTag t).length≤ max R t := by
        cases keep <;> simp [SealedTagTrialReply.zeroTag]
      have fact := added T R v n t m _ iv pad keep hm ht (BitString.length_of_mem_support_uniformList hi)
        (BitString.length_of_mem_support_uniformList hp)
      refine ⟨⟨by have := hs.1;simp;omega,?_,?_,?_⟩,fact.2.1⟩
      · exact List.forall_mem_cons.mpr ⟨fact.1,hs.2.1⟩
      · exact List.forall_mem_cons.mpr ⟨fact.2.1,hs.2.2.1⟩
      · exact List.forall_mem_cons.mpr ⟨fact.2.2,hs.2.2.2⟩
    · simp only [admit,decide_false,SealedTagTrialReply.outcome,Bool.false_eq_true,ite_false,PMF.mem_support_pure_iff] at hz
      subst z;exact ⟨hs,by simp⟩
end Foundations.SealedTagTrialSpace
