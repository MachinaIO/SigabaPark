import Definitions.Def_Foundations_ThresholdBLSGroupedKernel

/-! Assemble a rectangular augmented matrix directly on tape. An unselected
owner contributes all-zero equations, keeping the solver dimensions public. -/
namespace Foundations.ThresholdBLSPackedKernel
open SigabaNeo Cslib ThresholdSpanTape ThresholdBLSSelection ThresholdBLSGroupReply
open SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes ThresholdBLSGroupedKernel
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
variable (M : Row counts → Linear q d)
def zeroEq : Equation q d := (0,0)
noncomputable def rows (J : Finset (Fin n)) :=
  (order counts).map (fun i => if i.1∈J then equation (M i) else zeroEq)
noncomputable def entries (w : ℕ) :=
  (order counts).map fun i => (word w (equation (M i)),word w (zeroEq (q:=q) (d:=d)))
noncomputable def machine (w : ℕ) :=
  (ThresholdBLSGroupMask.machine counts).andThenLin (ThresholdBLSMaskChoice.machine (entries counts M w))

private theorem concat {α : Type} (xs : List α) (a b : α → List Bool) (sel : α → Bool) :
    ThresholdBLSMaskChoice.select (xs.map fun x => (a x,b x)) (xs.map sel) =
    (xs.map fun x => if sel x then a x else b x).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : sel x <;> simp [ThresholdBLSMaskChoice.select,h,ih]

theorem prepare (w : ℕ) (J : Finset (Fin n)) :
    (machine counts M w).run (List.ofFn fun i => decide (i∈J)) =
      PMF.pure (((rows counts M J).map (word w)).flatten) := by
  have bits : (List.ofFn fun i => decide ((row counts i).1∈J)) =
      (order counts).map (fun j => decide (j.1∈J)) := by
    apply List.ext_getElem <;> simp [row]
    intros
    rfl
  rw [machine,Machine.run_andThenLin,ThresholdBLSGroupMask.run,PMF.pure_bind,bits,
    ThresholdBLSMaskChoice.law _ _ (by simp [entries]),entries,concat]
  simp [rows,List.map_map,Function.comp_def,apply_ite (word w)]

theorem kernel (J : Finset (Fin n))
    (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,ThresholdSpanEliminate.solve (rows counts M J)=some u ∧
      ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  obtain ⟨v,hv⟩ := ThresholdSpanSharing.invisible_direction M _ denied
  obtain ⟨u,hu,good⟩ := ThresholdSpanEliminate.solve_witness (rows counts M J) v (by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    split
    next hi => exact (holds _ _).2 (hv ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
    next => simp [ThresholdSpanEliminate.holds,ThresholdSpanEliminate.dot,zeroEq])
  refine ⟨u,hu,fun i hi => (holds _ _).1 ?_⟩
  have e := good _ (List.mem_map_of_mem (f:=fun i : Row counts => if i.1∈J then equation (M i) else zeroEq) (member counts i))
  simpa [hi] using e

private theorem maskSize (xs : List ℕ) :
    (xs.map (fun x => x+x+8)).sum=2*xs.sum+8*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem cost (w : ℕ) :
    let R := (List.ofFn counts).sum
    (machine counts M w).cost ≤ 500000*(1000000000000000000*(n+(2*R+8*n)+12)^3)*
        (1000000000000000000*(R+R*(w*d+w+(w*d+w)+8)+12)^3) := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left
    simpa only [maskSize,List.length_ofFn] using ThresholdBLSGroupMask.cost counts
  · simpa [entries,word,ThresholdBLSMaskChoice.size,List.map_map,Function.comp_def,length_order,
      Nat.mul_comm] using ThresholdBLSMaskChoice.cost (entries counts M w)

end Foundations.ThresholdBLSPackedKernel
