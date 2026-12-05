import Definitions.Def_Foundations_IDPrivateClose
import Definitions.Def_Foundations_IDPrivateTransition
/-! # Distribution of replies and saved words for a single opaque verifier
The native game's public decision and the corresponding private register are
projected jointly. The characterization covers repeated and malformed calls. -/
namespace Foundations.IDPrivateSlotLaw
open SigabaNeo Cslib IDHostCircuit IDPrivateBank IDPrivateProjection
def step (op : Bool) (old q v : W) : W × W :=
  if op then if old=[] then (encodeTuple [[],nth 0 v],live (nth 1 v)) else ([],old)
  else if nth 0 old=[true] then if q=encodeTuple [[],nth 1 q] then (encBit (v==encBit true),retired) else ([],old)
  else ([],old)
theorem inactive (v : W) : live v≠[] := by simp [live,SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame]
theorem dead : retired≠([] : W) := by decide
theorem run (p : ID.Params) (I : Impl ID.sig) (vk q : W) (s : ID.GameState) (op : Bool)
    (phase : s.impersonating=true) (ok : IDHonestReply.Inv s) :
    (IDRepeatedHost.single p I vk [] (if op then 4 else 5) q s).map report =
      (if op then (ID.verify1 p I vk q).map IDPrivateVerifier.record
       else ID.verify2 p I vk (nth 1 (register s)) (nth 1 q)).map (fun v => step op (register s) q v) := by
  obtain ⟨len,one⟩ := ok
  cases e : s.verifiers with
  | nil =>
    have zero : s.attempts=0 := by simpa [e] using len.symm
    have reg : register s=[] := by simp [register,e]
    cases op <;> simp only [Bool.false_eq_true,ite_true,ite_false]
    · rw [IDPrivateClose.idle _ _ _ _ s (Or.inl e)]
      simp [reg,step,nth,Turing.MultiTapeTM.unframe]
      exact (PMF.map_const ..).symm
    · rw [open_fresh _ _ _ _ s phase e zero]
      simp [reg,step,PMF.map_comp,Function.comp_def,IDPrivateVerifier.record,nth_tuple,List.getD]
  | cons head tail =>
    have length : tail.length=0 := by simp [e] at len;omega
    have t : tail=[] := List.length_eq_zero_iff.mp length
    subst tail
    have used : s.attempts=1 := by simpa [e] using len.symm
    cases head with
    | none =>
      have reg : register s=retired := by simp [register,e]
      cases op <;> simp only [Bool.false_eq_true,ite_true,ite_false]
      · rw [IDPrivateClose.idle _ _ _ _ s (Or.inr e)]
        simp [reg,step,retired,nth_tuple,List.getD]
        exact (PMF.map_const ..).symm
      · rw [open_used _ _ _ _ s phase used]
        simp [reg,step,dead]
        exact (PMF.map_const ..).symm
    | some a =>
      obtain ⟨v,b⟩ := a
      have reg : register s=live v := by simp [register,e]
      cases op <;> simp only [Bool.false_eq_true,ite_true,ite_false]
      · by_cases canonical : q=encodeTuple [[],nth 1 q]
        · let z := nth 1 q
          have h : q=encodeTuple [[],z] := canonical
          have law := finish_live p I vk v z s b e
          rw [←h] at law
          rw [law]
          simp only [reg,step,Bool.false_eq_true,ite_false,live,nth_tuple,List.getD_cons_zero,List.getD_cons_succ,
            ite_true,if_pos canonical];rfl
        · rw [IDPrivateClose.invalid _ _ _ _ s (len.trans_le one) canonical]
          simp only [reg,step,Bool.false_eq_true,ite_false,live,nth_tuple,List.getD_cons_zero,List.getD_cons_succ,
            ite_true,if_neg canonical]
          exact (PMF.map_const ..).symm
      · rw [open_used _ _ _ _ s phase used]
        simp [reg,step,inactive]
        exact (PMF.map_const ..).symm
end Foundations.IDPrivateSlotLaw
