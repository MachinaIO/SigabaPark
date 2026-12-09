import Definitions.Def_Foundations_CramerShoup_RedLocalDecrypt

/-! # Agreement of packed local decryption with the hybrid oracle -/
namespace Foundations.CSM.DecHistory
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState CramerShoup
open DecDispatch LocalDecrypt
variable (C : Comp)

theorem replay (s : Data) (q : Word) : seen s q = true ↔ q ∈ EncHistory.history s := by
  by_cases h : s.replay = [] <;> simp [seen,EncHistory.history,h,eq_comm]

theorem drop (b : Bool) (α β γ : ℕ) (r : Rest) (hv : C.P.Valid) (q : Word) (h : ciphertextBound C < q.length) :
    localLaw C b α β γ r q = PMF.pure [false] := by
  cases b
  · exact csDec_reject_long C hv r h
  · exact dqL_reject_long C hv α β γ r q h

theorem selected (s : Data) (q d : Word) (hg : LocalDecrypt.gate C s q = true) (hr : seen s q = false) :
    LocalDecrypt.law C (LocalDecrypt.gate C s q) s q d = symDec C s.key (rawC C q) := by
  simp [LocalDecrypt.law,hg,hr,action,request,symDec,(raw_lengths C q).2.2]

theorem ignored (s : Data) (q d : Word) (h : seen s q = true ∨ LocalDecrypt.gate C s q = false) :
    LocalDecrypt.law C (LocalDecrypt.gate C s q) s q d = PMF.pure (fallback (seen s q) d) := by
  rcases h with h|h
  all_goals
    simp [LocalDecrypt.law,h,action]
    exact PMF.map_const _ _

theorem law_eq (b : Bool) (s : Data) (t α β γ : ℕ) (r : Rest) (H : Setup C b s t α β γ r) (q : Word) :
    let dq := localLaw C b α β γ r
    let hist := EncHistory.history s
    ((dq q).bind (LocalDecrypt.law C (LocalDecrypt.gate C s q) s q)).map (fun a => (a,hist,false)) =
      hybO C false s.v s.w s.tag s.key dq (fun _ => False) (PKE.decOp,q) (hist,false) := by
  classical
  intro dq hist
  have hv : s.v.length = C.P.width := by rw [H.v,length_elt]
  have hw : s.w.length = C.P.width := by rw [H.w,length_elt]
  have ho : PKE.decOp ≠ PKE.encOp := by decide
  by_cases replayed : seen s q = true
  · have hm : q ∈ hist := (replay s q).mp replayed
    have hl : LocalDecrypt.law C (LocalDecrypt.gate C s q) s q = fun _ => PMF.pure [] := by
      funext d; simpa [fallback,replayed] using ignored C s q d (Or.inl replayed)
    simp [hybO,ho,hm,hl]
  · have hr : seen s q = false := Bool.eq_false_iff.mpr replayed
    have hm : q ∉ hist := fun h => replayed ((replay s q).mpr h)
    have hd := DecGate.dec_answer C s.v s.w s.tag s.key q dq hv hw H.tag (drop C b α β γ r H.valid)
    simp only [hybO,ho,hm,ite_false,hd]
    by_cases hg : DecGate.matchesPrefix C s.v s.w s.tag q
    · have hb : LocalDecrypt.gate C s q = true := by simp [LocalDecrypt.gate,hg]
      have hl : LocalDecrypt.law C (LocalDecrypt.gate C s q) s q = fun _ => symDec C s.key (rawC C q) :=
        funext (fun d => selected C s q d hb hr)
      simp only [if_pos hg,hl,PMF.bind_const]
      rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
      apply Cslib.Probability.PMF.bind_congr_on_support; intro a ha
      simp [Function.comp_def,raises,(AnswerRange.sym C H.domains _ _ _ ha).2]
    · have hb : LocalDecrypt.gate C s q = false := by simp [LocalDecrypt.gate,hg]
      have hl : LocalDecrypt.law C (LocalDecrypt.gate C s q) s q = PMF.pure := by
        funext d; simpa [fallback,hr] using ignored C s q d (Or.inr hb)
      simp only [if_neg hg,hl,PMF.bind_pure]
      rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
      apply Cslib.Probability.PMF.bind_congr_on_support; intro a ha
      simp [Function.comp_def,raises,(LocalDecrypt.range C b α β γ r q a ha H.domains).2]

end Foundations.CSM.DecHistory
