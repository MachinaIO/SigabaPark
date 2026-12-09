import Definitions.Def_Foundations_IDPrivateSlotLaw
import Definitions.Def_Foundations_IDPrivateCall
/-! # Point updates simulate the full bank of private verifiers
A step on one slot changes its own row and preserves all other sessions.
Both the raw reply and the updated serialized bank have the native joint law. -/
namespace Foundations.IDPrivateArrayLaw
open SigabaNeo Cslib IDHostCircuit IDPrivateProjection IDPrivateTransition IDPrivateSlotLaw
theorem unchanged (l : List W) (j : ℕ) (h : j<l.length) : l.set j (l.getD j [])=l := by
  simpa [List.getD,List.getElem?_eq_getElem h] using List.set_getElem_self (as:=l) h
theorem overwrite (op : Bool) (j : ℕ) (l : List W) (q v : W) (h : j<l.length) :
    after op j l q v=(let a := step op (l.getD j []) q v; (a.1,l.set j a.2)) := by
  cases op <;> simp only [after,step,Bool.false_eq_true,ite_true,ite_false]
  · by_cases a : nth 0 (l.getD j [])=[true]
    · rw [if_pos a,if_pos a]
      by_cases b : q=encodeTuple [[],nth 1 q]
      · rw [if_pos b,if_pos b]
      · rw [if_neg b,if_neg b];simp only [unchanged l j h]
    · rw [if_neg a,if_neg a];simp only [unchanged l j h]
  · by_cases a : l.getD j []=[]
    · rw [if_pos a,if_pos a]
    · rw [if_neg a,if_neg a];simp only [unchanged l j h]
theorem current {r : ℕ} (s : IDRepeatedHost.Store r) (j : Fin r) : (encode s).getD j []=register (s j) := by
  simp [encode,List.getD,j.isLt]
theorem transition {r : ℕ} (s : IDRepeatedHost.Store r) (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk q : W)
    (op : Bool) (phase : (s j).impersonating=true) (ok : IDHonestReply.Inv (s j)) :
    (IDPrivateCall.draw op p I vk q ((encode s).getD j [])).map (fun v => result (after op j (encode s) q v)) =
      (IDRepeatedHost.single p I vk [] (if op then 4 else 5) q (s j)).map (fun a =>
        result (a.1,encode (Function.update s j a.2))) := by
  let install := fun a : W × W => result (a.1,(encode s).set j a.2)
  have law := congrArg (PMF.map install) (IDPrivateSlotLaw.run p I vk q (s j) op phase ok)
  simp only [PMF.map_comp,Function.comp_def] at law
  have len : j.val<(encode s).length := by simp [encode,j.isLt]
  simp only [overwrite _ _ _ _ _ len,current,IDPrivateCall.draw,update]
  exact law.symm
end Foundations.IDPrivateArrayLaw
