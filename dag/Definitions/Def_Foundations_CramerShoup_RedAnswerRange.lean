import Definitions.Def_Foundations_CramerShoup_RedLineCall

/-! # Range and normalization of supported decryption replies -/
namespace Foundations.CSM.AnswerRange
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode CramerShoup
variable (C : Comp)

def Good (a : Word) := a.length ≤ Sz C ∧ PKE.encResult (PKE.decodeResult C.p a) = a

theorem reject : Good C [false] := by
  simp [Good,PKE.encResult,PKE.decodeResult,Sz]

theorem symmetric (hdom : C.pC.msgLens = C.p.msgLens) (r : Word × Word) :
    Good C (AE.decAnswerIn C.pC r) := by
  unfold AE.decAnswerIn
  split
  next h =>
    have hm : r.2.length ∈ C.p.msgLens := hdom ▸ h.2
    have hl := ElGamalM.le_length_encFinset hm
    simp [Good,PKE.encResult,PKE.decodeResult,show PKE.IsMsg C.p r.2 from hm,Sz]; omega
  next => exact reject C

theorem sym (hdom : C.pC.msgLens = C.p.msgLens) (k c a : Word) (h : a ∈ (symDec C k c).support) : Good C a := by
  unfold symDec at h; split at h
  · rw [PMF.mem_support_map_iff] at h; obtain ⟨r,_,rfl⟩ := h; exact symmetric C hdom r
  · rw [PMF.mem_support_pure_iff] at h; exact h ▸ reject C

theorem core (hdom : C.pC.msgLens = C.p.msgLens) (r : Rest) (v w z c a : Word)
    (h : a ∈ (decCore C r v w z c).support) : Good C a := by
  unfold decCore at h; split at h
  · rw [PMF.mem_support_bind_iff] at h; obtain ⟨k,_,hk⟩ := h; exact sym C hdom k c a hk
  · rw [PMF.mem_support_pure_iff] at h; exact h ▸ reject C

theorem real (hdom : C.pC.msgLens = C.p.msgLens) (r : Rest) (q a : Word)
    (h : a ∈ (csDec C r q).support) : Good C a := by
  unfold csDec at h; split at h
  · split at h
    · exact core C hdom _ _ _ _ _ a h
    · rw [PMF.mem_support_pure_iff] at h; exact h ▸ reject C
  · rw [PMF.mem_support_pure_iff] at h; exact h ▸ reject C

theorem line (hdom : C.pC.msgLens = C.p.msgLens) (r : Rest) (α β γ : ℕ) (q a : Word)
    (h : a ∈ (dqL C α r β γ q).support) : Good C a := by
  unfold dqL at h; split at h
  · rw [PMF.mem_support_pure_iff] at h; exact h ▸ reject C
  · exact real C hdom r q a h

end Foundations.CSM.AnswerRange
