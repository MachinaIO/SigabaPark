import Definitions.Def_Foundations_PKEHeaderDecRoutine

/-! Instruction counts for both CCA forwarding channels, including all
admission patterns and both replay scans. -/
namespace Foundations.PKE.HeaderBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM EtMR GlueP
open HeaderDriver HeaderGate HeaderAdmission

def guardBound (D Q N T C : ℕ) := 25*N+T*(8*C+20)+5*((Q+1)*(4*Q+2*D+3))+9*(Q+1)+110

theorem read_count (N : ℕ) : (readP N).pcount ≤ 25*N+40 := by
  simp [readP,pcount,pcount_rdN];omega

theorem guard_count (p : Params) (D Q N T C : ℕ) (enc single : Bool) :
    (guardP p D Q N T C enc single).pcount≤guardBound D Q N T C := by
  have hl : limit enc single T≤T := by unfold limit;split <;> omega
  have hr := (HeaderRoom.count C (limit enc single T)).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
  have ha : (admitP p D Q enc).pcount≤5*((Q+1)*(4*Q+2*D+3))+9*(Q+1)+1 := by
    cases enc
    · apply (dec_count Q D).trans
      gcongr <;> omega
    · exact enc_count .. 
  have := read_count N
  have := pcount_keepP [2,29,39]
  simp only [guardP,pcount,guardBound];omega

theorem enc_pre (Q C : ℕ) : (HeaderEncCall.pre Q C).pcount≤150*Q+C+140 := by
  have := pcount_keepP [2,19,36]
  simp only [HeaderEncCall.pre,pcount,pcount_rdN,pcount_mvL,pcount_frmN,DHM.pcount_emitW,List.length_replicate];omega

theorem enc_post (N C D : ℕ) : (HeaderEncCall.save N C D).pcount≤60*N+24*C+18*D+150 := by
  have := pcount_keepP [1,2]
  have := read_count N
  have := HeaderReplay.record_count C D
  simp only [HeaderEncCall.save,HeaderEncCall.restore,HeaderEncCall.arrange,pcount,pcount_frmN];omega

theorem dec_pre (N Q C D T : ℕ) : (HeaderDecCall.pre N Q C D T).pcount≤
    25*N+35*Q+C+2*(T*(8*(2*C+2*D+3)+8)+4)+300 := by
  have := read_count N
  have := pcount_keepP [1,2]
  have := pcount_keepP [2,19,36]
  have := HeaderReplay.count (2*C+2*D+3) T
  simp only [HeaderDecCall.pre,HeaderDecCall.start,HeaderDecCall.choose,HeaderDecCall.localP,
    HeaderDecCall.clean,HeaderDecCall.freshP,pcount,pcount_rdN,pcount_frmN,DHM.pcount_emitW,
    List.length_replicate,Bool.false_eq_true,ite_false,ite_true,nop];omega

private theorem sum_bound (ps : List MerkleTree.MTP.Pattern.Pat) (C : ℕ) (h : ∀ a∈ps,a.length≤C) :
    (ps.map List.length).sum≤ps.length*C := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    have := h a (by simp)
    have := ih (fun z hz => h z (by simp [hz]))
    simp [Nat.succ_mul];omega

theorem dec_post (p : Params) (D C : ℕ) : (HeaderDecReturn.program p D C).pcount≤
    5*((C+1)*C)+9*(C+1)+2*D+100 := by
  let ps := HeaderDecReturn.lengths p C
  have hl : ps.length≤C+1 := by
    simpa [ps,HeaderDecReturn.lengths,candidates] using
      (List.length_filter_le (fun n => decide (n∈p.msgLens)) (List.range (C+1)))
  have hs := sum_bound ps C (by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp (List.mem_filter.mp hn).1
    simp;omega)
  have hb := hs.trans (Nat.mul_le_mul_right _ hl)
  have hh : (scan ps).pcount≤5*((C+1)*C)+9*(C+1)+1 := by apply (scan_cost ps).trans;gcongr
  have := pcount_keepP [1,2]
  dsimp only [ps] at hh
  simp only [HeaderDecReturn.program,HeaderDecReturn.answerP,HeaderDecReturn.no,HeaderDecReturn.yes,pcount,pcount_mvL];omega

end Foundations.PKE.HeaderBudget
