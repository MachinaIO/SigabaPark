import Definitions.Def_Foundations_ThresholdSpanPivotBatch
import Definitions.Def_Foundations_GQCost

/-! The cost of the prepared elimination loop is polynomial in the bit
width of the prime, the packet length, and the number of updated entries. -/
namespace Foundations.ThresholdSpanPivotCost
open SigabaNeo SigabaNeo.Lattices.Algo MerkleBounds GQCost ShamirRoot RSAHashWires RSAHashStages CurveField
open ThresholdSpanPivotTape ThresholdSpanPivotBatch

theorem arithmetic : Poly W (fun q => (cell q).bound) := by
  have w : Poly W W := linear (by intro i;omega)
  have pow (T : ℕ → ℕ) (ht : Poly W T) : Poly W (fun q => (LogFieldShift.power (W q) (T q)).bound) := by
    unfold LogFieldShift.power ShamirRoot.seq unbox AccumulatorBinding.unboxBound
    dsimp only
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have neg : Poly W (fun q => (pad q true).bound) := by
    unfold pad
    dsimp only
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  simp only [cell,ops,compile]
  apply sqStage (b := fun q => route (sizes q 8) (.reg 0))
  case hb =>
    apply rt <;> simp [bytes,sizes,width,List.replicate_succ] <;>
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  case ha =>
    apply sqStage (sv _ _ _ ?_ ?_ (pow W w))
    apply sqStage (sv _ _ _ ?_ ?_ (pow _ (MerkleBounds.const 1)))
    apply sqStage (sv _ _ _ ?_ ?_ (pow _ (MerkleBounds.const 1)))
    apply sqStage (sv _ _ _ ?_ ?_ neg)
    apply rt
    all_goals
      try simp [sizes,Op.arg,Op.fermat,Op.times,Op.minus,Arg.expr,tuple,width,bytes,AdditivePad.word,List.replicate_succ]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem uniform : ∃ K e : ℕ,∀ q L m : ℕ,(batch q L m).cost≤K*(W q+L+m+1)^e := by
  obtain ⟨A,d,cellCost⟩ := arithmetic
  obtain ⟨B,f,loopCost⟩ := ThresholdSpanPivotBatch.cost
  let z := fun i : ℕ × ℕ × ℕ => W i.1+i.2.1+i.2.2
  have w : Poly z (fun i => W i.1) := linear (by intro i;dsimp [z];omega)
  have l : Poly z (fun i => i.2.1) := linear (by intro i;dsimp [z];omega)
  have m : Poly z (fun i => i.2.2) := linear (by intro i;dsimp [z];omega)
  have a := ((MerkleBounds.const A).mul ((w.add (MerkleBounds.const 1)).pow d)).of_le (fun i => cellCost i.1)
  obtain ⟨K,e,h⟩ := ((MerkleBounds.const B).mul (((((a.add w).add l).add m).add (MerkleBounds.const 1)).pow f)).of_le (fun i => loopCost i.1 i.2.1 i.2.2)
  exact ⟨K,e,fun q L m => h (q,L,m)⟩
end Foundations.ThresholdSpanPivotCost
