import Definitions.Def_Foundations_SigmaReplayJobPreparation

namespace Foundations.SigmaReplayJobCost
open SigabaNeo Cslib SigmaReplayJobPreparation RSAHashWires RSAHashStages GQTape
open MerkleBounds GQCost
theorem joins (n : ℕ) (ks : List ℕ) (es : List Expr) (m : ℕ) (h : ∀ e∈es,width n ks e≤m) :
    width n ks (join es)≤es.length*m := by
  induction es with
  | nil => simp [join,width]
  | cons a es ih =>
    have w := h a (by simp)
    have r := ih (fun e he => h e (by simp [he]))
    change width n ks a+width n ks (join es)≤(es.length+1)*m
    rw [Nat.add_mul,one_mul];omega
def jbound (B h c : ℕ) := 2*(B+c+2*(B*h)+h)+4
theorem job (B h c n : ℕ) (i : Fin B) : width n (lens B h c) (jobArg i)≤jbound B h c := by
  let ks := lens B h c
  have idx (j : Fin B) : width n ks (.reg (j.val+2))=h := by simp [ks,lens,width,List.getElem?_replicate,j.isLt]
  have all (e) (he : e∈indices B) : width n ks e≤h := by
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp he;exact (idx a).le
  have p := joins n ks ((indices B).take i) h (fun e he => all _ (List.mem_of_mem_take he))
  have s := joins n ks ((indices B).drop (i+1)) h (fun e he => all _ (List.mem_of_mem_drop he))
  have pl : ((indices B).take i).length≤B := by simp [indices]
  have sl : ((indices B).drop (i+1)).length≤B := by simp [indices]
  have p' := p.trans (Nat.mul_le_mul_right h pl)
  have s' := s.trans (Nat.mul_le_mul_right h sl)
  change width n ks (jobArg i)≤_
  simp only [jobArg,tuple,width,List.length_nil,SigmaReplayTapeLayout.selector,List.length_ofFn]
  change 2*(B+c)+1+(2*width n ks (join ((indices B).take i))+1+
    (2*width n ks (.reg (i.val+2))+1+(2*width n ks (join ((indices B).drop (i.val+1)))+1+0)))≤_
  rw [idx];unfold jbound;omega
theorem expression (B h c n : ℕ) : width n (lens B h c) (expr B)≤2*B+2*B*jbound B h c+2 := by
  have all := joins n (lens B h c) (List.ofFn fun i : Fin B => jobArg i) (jbound B h c)
    (by intro e he;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he;exact job ..)
  rw [List.length_ofFn] at all
  change (2*B+1)+(2*width n (lens B h c) (join (List.ofFn fun i : Fin B => jobArg i))+1+0)≤_
  rw [Nat.mul_assoc];omega
theorem uniform : ∃ K d : ℕ,∀ B h c,(prep B h c).M.cost≤K*(B+h+c+1)^d := by
  let z := fun i : ℕ × ℕ × ℕ => i.1+i.2.1+i.2.2
  have b : Poly z (fun i => i.1) := linear (by intro i;dsimp [z];omega)
  have h : Poly z (fun i => i.2.1) := linear (by intro i;dsimp [z];omega)
  have c : Poly z (fun i => i.2.2) := linear (by intro i;dsimp [z];omega)
  have pre : Poly z (fun i => (prep i.1 i.2.1 i.2.2).bound) := by
    apply rt
    · simp only [lens,bytes,List.cons_append,List.nil_append,List.sum_cons,List.length_cons,List.length_replicate,
        List.sum_replicate,smul_eq_mul]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    · apply Poly.of_le _ (fun i : ℕ × ℕ × ℕ => expression i.1 i.2.1 i.2.2 (bytes (lens i.1 i.2.1 i.2.2)))
      unfold jbound
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨K,d,H⟩ := pre.of_le (fun i => ShamirRoot.Stage.cost (prep i.1 i.2.1 i.2.2))
  exact ⟨K,d,fun B h c => H (B,h,c)⟩
end Foundations.SigmaReplayJobCost
