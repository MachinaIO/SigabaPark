import Definitions.Def_Foundations_GQCost
import Definitions.Def_Foundations_ThresholdBLSQuadratic

/-! Each fixed straight-line program of base-field operations has a polynomial clock in the field bit width. -/
namespace Foundations.ThresholdBLSFieldCost
open SigabaNeo SigabaNeo.Lattices.Algo MerkleBounds GQCost ShamirRoot RSAHashWires RSAHashStages CurveField

theorem op (o : Op) : Poly W (fun p => (o.stage p).bound) := by
  have w : Poly W W := linear (by intro i;omega)
  have pow (T : ℕ → ℕ) (ht : Poly W T) : Poly W (fun q => (LogFieldShift.power (W q) (T q)).bound) := by
    unfold LogFieldShift.power ShamirRoot.seq unbox AccumulatorBinding.unboxBound
    dsimp only
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have pad' (b : Bool) : Poly W (fun q => (pad q b).bound) := by
    unfold pad
    dsimp only
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  fin_cases o
  · exact pad' false
  · exact pad' true
  · exact pow _ (MerkleBounds.const 1)
  · exact pow W w

theorem arg (n : ℕ) (a : Arg) : Poly W (fun p => width (bytes (sizes p n)) (sizes p n) (a.expr p)) := by
  apply (linear (f:=W) (by intro p;omega) : Poly W W).of_le
  intro p
  rcases a with ⟨b,j⟩
  cases b
  · simp [Arg.expr,width,AdditivePad.word,CurveField.W]
  · by_cases hj : j<n <;> simp [Arg.expr,width,sizes,List.getElem?_replicate,hj]

theorem layout (n : ℕ) : Poly W (fun p => bytes (sizes p n)) := by
  simp [bytes,sizes]
  have w : Poly W W := linear (by intro i;omega)
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem arguments (n : ℕ) (i : Instr) : Poly W (fun p => width (bytes (sizes p n)) (sizes p n)
    (i.op.arg p (i.a.expr p) (i.b.expr p))) := by
  rcases i with ⟨o,a,b⟩
  have ha := arg n a
  have hb := arg n b
  have w : Poly W W := linear (by intro i;omega)
  fin_cases o <;> simp only [Op.arg,tuple,width,AdditivePad.word,length_toBits,List.length_nil]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem program (code : List Instr) (n : ℕ) : Poly W (fun p => (compile p code n).bound) := by
  induction code generalizing n with
  | nil => exact rt _ _ (layout n) (layout n)
  | cons i is ih => exact sqStage (sv _ _ _ (layout n) (arguments n i) (op i.op)) (ih (n+1))

end Foundations.ThresholdBLSFieldCost
