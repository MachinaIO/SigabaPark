import Definitions.Def_Foundations_SigmaAdaptiveTranspose

namespace Foundations.SigmaAdaptiveTransposeCost
open SigabaNeo Cslib RSAHashWires RSAHashStages
open SigmaAdaptiveTranspose
open SigmaAdaptiveSchedule (Config sizes)
theorem concat (n : ℕ) (ks : List ℕ) (xs : List Expr) (Z : ℕ) (h : ∀ e∈xs,width n ks e≤Z) :
    width n ks (catAll xs)≤xs.length*Z := by
  induction xs with
  | nil => simp [catAll,width]
  | cons e es ih =>
    have first := h e (by simp)
    have rest := ih (fun z hz => h z (by simp [hz]))
    simp only [catAll,width,List.length_cons,Nat.succ_mul es.length];omega
theorem gridB (c : Config) (n : ℕ) (ks : List ℕ) : width n ks (grid c)≤c.i.B*(c.i.g+1) := by
  have row (j : ℕ) : width n ks (line c j)≤c.i.g+1 := by
    apply (concat n ks _ 1 ?_).trans
    · simp
    · intro e he;obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
      simp [SigmaAdaptiveTranspose.bit,width]
  unfold grid
  apply (concat n ks _ (c.i.g+1) ?_).trans
  · simp
  · intro e he;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he;exact row _
theorem wireB (c : Config) :
    width (bytes (widths c)) (widths c) (wire c) ≤ 2*(c.i.g+c.i.n+c.i.B*(c.i.g+1)+c.i.B+c.i.B*c.i.record)+5 := by
  have v := gridB c (bytes (widths c)) (widths c)
  simp only [wire,tuple,width,List.length_nil]
  simp only [widths,sizes,List.cons_append,List.nil_append,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at v ⊢
  omega
theorem bytesB (c : Config) : bytes (widths c)=
    2*(c.i.g+c.i.n+c.i.B+c.i.B*c.i.record+(c.i.g+1)*c.i.B)+4+(c.i.g+1) := by
  simp [bytes,widths,sizes,List.sum_replicate];ring
end Foundations.SigmaAdaptiveTransposeCost
