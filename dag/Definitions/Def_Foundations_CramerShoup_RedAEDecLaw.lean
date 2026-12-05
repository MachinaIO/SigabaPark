import Definitions.Def_Foundations_CramerShoup_RedInstalledDec
import Definitions.Def_Foundations_CramerShoup_RedForwardHistory

/-! # Forwarded AE decryption with a replay-consistent host history -/
namespace Foundations.CSM.AEDecLaw
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace QueryState CramerShoup DecDispatch
variable (C : Comp)

theorem reply (b : Bool) (k : Word) (s : Data) (x d : Word) (cs : List Word)
    (hd : C.pC.msgLens = C.p.msgLens) (hh : EncHistory.history s = cs.map (ForwardHistory.wrapped s)) :
    let g := LocalDecrypt.gate C s x
    let rep := seen s x
    (AE.ccaOracle C.pC C.e true b k (1,request C g rep x) cs).map
      (fun z => (if action g rep = [] then fallback rep d else z.1.take (Sz C),z.2)) =
      (LocalDecrypt.law C g {s with key := k} x d).map (fun a => (a,cs)) := by
  intro g rep
  by_cases sel : (!rep && g) = true
  · have nr : rep = false := by cases h : rep <;> simp_all
    have hg : g = true := by simpa [nr] using sel
    have hm : x ∉ cs.map (ForwardHistory.wrapped s) := by
      rw [← hh,← DecHistory.replay]; exact fun hn => Bool.noConfusion (nr.symm.trans hn)
    have matchPre : DecGate.matchesPrefix C s.v s.w s.tag x := by simpa [g,LocalDecrypt.gate] using hg
    have neq : rawC C x ∉ cs := by
      intro hx
      have he : x = ForwardHistory.wrapped s (rawC C x) := matchPre
      exact hm (he ▸ List.mem_map_of_mem hx)
    have rep' : seen {s with key := k} x = false := nr
    simp only [action,request,nr,hg,rep',Bool.not_false,Bool.true_and,ite_true,LocalDecrypt.law]
    simp only [AE.ccaOracle,show (1 : Fin 2) ≠ 0 from by decide,ite_false,neq,PMF.map_comp,Function.comp_def]
    apply Cslib.Probability.PMF.map_congr_on_support; intro z _
    simp [List.take_of_length_le (AnswerRange.symmetric C hd z).1]
  · have act : action g rep = [] := by simp [action,sel]
    have rep' : seen {s with key := k} x = rep := rfl
    simp only [act,LocalDecrypt.law,rep',ite_true,PMF.map_const,PMF.pure_map]
    by_cases hm : request C g rep x ∈ cs
    · simp [AE.ccaOracle,hm,PMF.map_comp,Function.comp_def]; exact (PMF.map_const _ _).symm
    · simp [AE.ccaOracle,hm,PMF.map_comp,Function.comp_def,PMF.map_const]

end Foundations.CSM.AEDecLaw
