import Definitions.Def_Foundations_ThresholdSpanBufferTape
import Definitions.Def_Foundations_ThresholdSpanDynamicRestoreCost
/-! Uniform bounds on the two fixed-width row transitions. -/
set_option maxRecDepth 8192
namespace Foundations.ThresholdSpanBufferCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField MerkleBounds ShamirRoot RSAHashStages RSAHashWires
open ThresholdSpanBufferTape ThresholdSpanPackedRows
open ThresholdSpanMatrixPass (point)
structure Inputs where
  q : ℕ
  m : ℕ
  n : ℕ
  [prime : Fact q.Prime]
attribute [instance] Inputs.prime
def size (i : Inputs) := i.m+i.n+i.q.size
abbrev P := Poly size
theorem wP : P (fun i => W i.q) := (linear (z:=size) (f:=fun i => i.q.size) (by intro i;unfold size;omega)).add (MerkleBounds.const 1)
theorem mP : P Inputs.m := linear (by intro i;unfold size;omega)
theorem nP : P Inputs.n := linear (by intro i;unfold size;omega)
theorem cellsP : P (fun i => cells (i.m+1) i.n) := (mP.add (MerkleBounds.const 1)).mul (nP.add (MerkleBounds.const 1))
theorem rowP : P (fun i => rowBytes i.q i.m i.n) := wP.mul cellsP
theorem collectedBound {m n : ℕ} (L : ℕ) (ks : List ℕ) (f : Fin m → Fin (n+1) → Expr) (w : ℕ)
    (h : ∀ i j,width L ks (f i j)≤w) : width L ks (collect m n f)≤cells m n*w := by
  apply (ThresholdSpanAffineCost.catBound _ _ _ w ?_).trans_eq (by simp)
  intro e he;obtain ⟨z,rfl⟩ := List.mem_ofFn.mp he;apply h
theorem shiftP (L : Inputs → ℕ) (ks : Inputs → List ℕ) (reg : ℕ) :
    P (fun i => width (L i) (ks i) (shifted i.q i.m i.n reg)) := by
  apply (cellsP.mul wP).of_le
  intro i
  apply collectedBound
  intro l j
  cases l using Fin.lastCases with
  | last => simp [width,word,AdditivePad.word]
  | cast k => simp only [Fin.lastCases_castSucc];exact Nat.min_le_left .. 
theorem pushP (L : Inputs → ℕ) (ks : Inputs → List ℕ) (a b : ℕ) :
    P (fun i => width (L i) (ks i) (pushed i.q i.m i.n a b)) := by
  apply (cellsP.mul wP).of_le
  intro i
  apply collectedBound
  intro l j
  cases l using Fin.cases <;> exact Nat.min_le_left ..
theorem headP (L : Inputs → ℕ) (ks : Inputs → List ℕ) (r : ℕ) :
    P (fun i => width (L i) (ks i) (headRow i.q i.m i.n r)) := by
  apply ((nP.add (MerkleBounds.const 1)).mul wP).of_le
  intro i;apply (ThresholdSpanAffineCost.catBound _ _ _ (W i.q) ?_).trans_eq (by simp)
  intro e he;obtain ⟨z,rfl⟩ := List.mem_ofFn.mp he;exact Nat.min_le_left ..
theorem coeffP (L : Inputs → ℕ) (ks : Inputs → List ℕ) (r : ℕ) :
    P (fun i => width (L i) (ks i) (headCoeff i.q i.m i.n r)) := by
  apply (nP.mul wP).of_le
  intro i;apply (ThresholdSpanAffineCost.catBound _ _ _ (W i.q) ?_).trans_eq (by simp)
  intro e he;obtain ⟨z,rfl⟩ := List.mem_ofFn.mp he;exact Nat.min_le_left ..
theorem rhsP (L : Inputs → ℕ) (ks : Inputs → List ℕ) (r : ℕ) :
    P (fun i => width (L i) (ks i) (headRhs i.q i.m i.n r)) :=
  wP.of_le fun _ => Nat.min_le_left ..
theorem passP : P (fun i => (packedPass i.q i.m i.n).bound) := by
  obtain ⟨c,k,h⟩ := ThresholdSpanDynamicPass.uniform
  apply GQCost.sqStage (((MerkleBounds.const c).mul ((((wP.add (mP.add (MerkleBounds.const 1))).add nP).add (MerkleBounds.const 1)).pow k)).of_le
    (fun i => h ⟨i.q,i.m+1,i.n⟩)) (GQCost.rt _ _ ?_ ?_)
  · simp only [bytes,List.sum_replicate_nat,List.length_replicate]
    with_reducible repeat' first | exact cellsP | exact wP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  · apply (cellsP.mul wP).of_le
    intro i
    apply (ThresholdSpanAffineCost.catBound _ _ _ (W i.q) ?_).trans_eq (by rw [List.length_ofFn])
    intro e he;obtain ⟨z,rfl⟩ := List.mem_ofFn.mp he
    simp [width,List.getElem?_replicate,z.isLt]
theorem restoreP : P (fun i => (ThresholdSpanDynamicRestore.machine i.q i.n).bound) := by
  obtain ⟨c,k,h⟩ := ThresholdSpanDynamicRestoreCost.uniform
  exact ((MerkleBounds.const c).mul (((wP.add nP).add (MerkleBounds.const 1)).pow k)).of_le (fun i => h ⟨i.q,i.n⟩)
local macro "arithmetic" : tactic => `(tactic|
  with_reducible repeat' first | assumption | apply shiftP | apply pushP | apply coeffP | apply headP | apply rhsP | exact rowP | exact cellsP | exact wP | exact nP | exact mP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul)
theorem forwardP : P (fun i => (forward i.q i.m i.n).bound) := by
  apply GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ passP) (GQCost.rt _ _ ?_ ?_)
  all_goals
    simp only [argument,tuple,bytes,fSizes,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    arithmetic
theorem backwardP : P (fun i => (backward i.q i.m i.n).bound) := by
  apply GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ restoreP) (GQCost.rt _ _ ?_ ?_)
  all_goals
    simp only [bArg,tuple,bytes,bSizes,ThresholdSpanSolverStep.outSize,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    arithmetic
end Foundations.ThresholdSpanBufferCost
