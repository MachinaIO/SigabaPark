import Definitions.Def_Foundations_ThresholdBLSFieldCost
import Definitions.Def_Foundations_ThresholdBLSQuadraticCode

/-! Polynomial clocks for the two-coordinate field operations and their finite straight-line compositions on the twist. -/
namespace Foundations.ThresholdBLSExtensionCost
open SigabaNeo Pairing MerkleBounds GQCost RSAHashWires RSAHashStages ShamirRoot ThresholdBLSQuadratic
open ThresholdBLSQuadraticCode
def widthP (P : Certified.Params) := CurveField.W P.val.p

theorem projection (o : Operation) : Poly widthP (fun P =>
    (route (CurveField.sizes P.val.p ((code o).length+4)) (out o)).bound) := by
  apply rt
  · obtain ⟨K,e,h⟩ := ThresholdBLSFieldCost.layout ((code o).length+4)
    exact ⟨K,e,fun P => h P.val.p⟩
  · have w : Poly widthP (fun P => CurveField.W P.val.p) := linear (by intro i;unfold widthP;omega)
    cases o <;> simp [code,out,tuple,width,CurveField.sizes,List.replicate_succ]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem arithmetic (o : Operation) : Poly widthP (fun P => (stage P o).bound) := by
  obtain ⟨K,e,h⟩ := ThresholdBLSFieldCost.program (code o) 4
  have hc : Poly widthP (fun P => (CurveField.compile P.val.p (code o) 4).bound) := ⟨K,e,fun P => h P.val.p⟩
  exact ((MerkleBounds.const 500000).mul hc).mul (projection o)

theorem word : Poly widthP (fun P => size P) := by
  have w : Poly widthP (fun P => CurveField.W P.val.p) := linear (by intro i;unfold widthP;omega)
  exact ((MerkleBounds.const 4).mul w).add (MerkleBounds.const 2)

theorem packet (n : ℕ) : Poly widthP (fun P => bytes (layout P n)) := by
  simp [layout,bytes]
  have w := word
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem argument (n : ℕ) (s : Source) : Poly widthP (fun P => width (bytes (layout P n)) (layout P n) (s.expr P)) := by
  apply word.of_le
  intro P
  cases s with
  | literal x => simp [Source.expr,width,wire_len]
  | reg j => by_cases h : j<n <;> simp [Source.expr,width,layout,List.getElem?_replicate,h]

theorem program (is : List Instr) (n : ℕ) : Poly widthP (fun P => (compile P is n).bound) := by
  induction is generalizing n with
  | nil => exact rt _ _ (packet n) (packet n)
  | cons i is ih =>
    exact sqStage (sv _ _ _ (packet n) ((argument n i.left).add (argument n i.right)) (arithmetic i.op)) (ih (n+1))

end Foundations.ThresholdBLSExtensionCost
