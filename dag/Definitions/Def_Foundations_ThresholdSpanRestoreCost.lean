import Definitions.Def_Foundations_ThresholdSpanRestoreTape
import Definitions.Def_Foundations_ThresholdSpanAffineCost

/-! Uniform description and clock bound for a complete modular back
substitution step, including two runtime vectors and the pivot lookup. -/
namespace Foundations.ThresholdSpanRestoreCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashWires RSAHashStages MerkleBounds GQCost ShamirRoot CurveField
open ThresholdSpanRestoreTape
open ThresholdSpanMatrixPass (get)
structure Inputs where
  q : ℕ
  n : ℕ
  j : Fin n
  [prime : Fact q.Prime]
attribute [instance] Inputs.prime
def size (i : Inputs) := W i.q+i.n

theorem uniform : ∃ K e : ℕ,∀ i : Inputs,(ThresholdSpanRestoreTape.machine i.q i.j).bound≤K*(size i+1)^e := by
  change Poly size _
  have w : Poly size (fun i => W i.q) := linear (by intro i;unfold size;omega)
  have n : Poly size Inputs.n := linear (by intro i;unfold size;omega)
  have cell : Poly size (fun i => (ThresholdSpanPivotTape.cell i.q).bound) := by
    obtain ⟨K,e,h⟩ := ThresholdSpanPivotCost.arithmetic
    exact ((MerkleBounds.const K).mul ((w.add (MerkleBounds.const 1)).pow e)).of_le (fun i => h i.q)
  have dc := ThresholdSpanAffineCost.dot (q:=Inputs.q) w n
  have lastW : Poly size (fun i => width (bytes (W i.q::W i.q::W i.q::lens (W i.q) i.n))
      (W i.q::W i.q::W i.q::lens (W i.q) i.n) (splice i.q i.j)) := (n.mul w).of_le (by
    intro i
    apply (ThresholdSpanAffineCost.catBound _ _ _ (W i.q) ?_).trans_eq (by simp)
    intro z hz;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    split
    · simp [width]
    · exact Nat.min_le_left ..)
  unfold ThresholdSpanRestoreTape.machine
  apply sqStage (sv _ _ _ ?_ ?_ dc) (sqStage (sv _ _ _ ?_ ?_ cell) (sqStage (sv _ _ _ ?_ ?_ cell) (rt _ _ ?_ lastW)))
  all_goals
    simp only [ThresholdSpanRestoreTape.lens,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,argDot,delta,newX,ThresholdSpanMatrixPass.get,
      tuple,width,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,PrimeShamirTapeSchemes.pack_length,word,AdditivePad.word,length_toBits]
    try simp only [Nat.min_def]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  all_goals
    apply (w.of_le ?_)
    intro i
    split <;> omega
end Foundations.ThresholdSpanRestoreCost
