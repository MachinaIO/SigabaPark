import Definitions.Def_Foundations_ThresholdBLSCurveBudget
import Definitions.Def_Foundations_ThresholdBLSExtensionCost

/-! Charge the complete G2 addition circuit, including curve-dependent literals
and exceptional point cases, in the prime's bit width. -/
namespace Foundations.ThresholdBLSTwistBudget
open SigabaNeo SigabaNeo.Lattices.Algo Pairing MerkleBounds GQCost RSAHashWires RSAHashStages ShamirRoot
open ThresholdBLSQuadraticCode ThresholdBLSQuadratic ThresholdBLSTwistPorts
open ThresholdBLSExtensionCost (widthP)
abbrev B := Poly widthP
theorem fieldWidth : B (fun P => CurveField.W P.val.p) := linear (by intro P;unfold widthP;omega)
theorem coordWidth : B (fun P => P.val.curve.width) :=
  fieldWidth.of_le (fun P => CurveAffine.width_le P.val.curve (Params.primes_of_check P.property.1).1.pos)
theorem pointWidth : B pointSize := ((MerkleBounds.const 4).mul coordWidth).add (MerkleBounds.const 1)

private theorem arg (n : ℕ) (s : Certified.Params → Source) :
    B (fun P => width (bytes (layout P n)) (layout P n) ((s P).expr P)) := by
  apply ThresholdBLSExtensionCost.word.of_le
  intro P
  cases h : s P with
  | literal x => simp [Source.expr,width,wire_len]
  | reg j => by_cases hj : j<n <;> simp [Source.expr,width,layout,List.getElem?_replicate,hj]

private theorem cons (n : ℕ) (o : Operation) (a b : Certified.Params → Source)
    (tail : Certified.Params → List Instr)
    (ih : B (fun P => (compile P (tail P) (n+1)).bound)) :
    B (fun P => (compile P (⟨o,a P,b P⟩ :: tail P) n).bound) :=
  sqStage (sv _ _ _ (ThresholdBLSExtensionCost.packet n) ((arg n a).add (arg n b))
    (ThresholdBLSExtensionCost.arithmetic o)) ih

private theorem tangent : B (fun P => (compile P (ThresholdBLSTwistAffine.tangent P) 4).bound) := by
  unfold ThresholdBLSTwistAffine.tangent
  repeat' apply cons
  exact ThresholdBLSExtensionCost.program [] _

private theorem subPoly {a b : Certified.Params → ℕ} (h : B a) : B (fun P => a P-b P) :=
  h.of_le (fun _ => Nat.sub_le ..)
private theorem minPoly {a b : Certified.Params → ℕ} (h : B a) : B (fun P => min (a P) (b P)) :=
  h.of_le (fun _ => Nat.min_le_left ..)

local macro "wire_size" : tactic => `(tactic|
  (simp [bytes,width,tuple,layout,CurveField.sizes,List.replicate_succ,
     ThresholdBLSTwistPorts.point,strip,ThresholdBLSTwistPorts.coord,field,next,packExpr,wire_len,point_len];
   with_reducible repeat' first | exact ThresholdBLSExtensionCost.word | exact pointWidth | exact fieldWidth | exact coordWidth | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply subPoly | apply minPoly))

private theorem affine (tan : Bool) : B (fun P => (ThresholdBLSTwistAffine.machine P tan).bound) := by
  cases tan
  all_goals apply sqStage _ (sqStage (rt _ _ _ _) (rt _ _ _ _))
  · exact ThresholdBLSExtensionCost.program _ _
  · change B (fun P => bytes (layout P 14));exact ThresholdBLSExtensionCost.packet 14
  · change B (fun P => width (bytes (layout P 14)) (layout P 14) (.cat (.reg 3) (.reg 0)));wire_size
  · wire_size
  · wire_size
  · exact tangent
  · change B (fun P => bytes (layout P 16));exact ThresholdBLSExtensionCost.packet 16
  · change B (fun P => width (bytes (layout P 16)) (layout P 16) (.cat (.reg 3) (.reg 0)));wire_size
  · wire_size
  · wire_size

open ThresholdBLSTwistCases
theorem addition : B (fun P => (ThresholdBLSTwistAdd.machine P).bound) := by
  have testB : B (fun P => (test P).bound) := sqStage (cmp_bound ThresholdBLSExtensionCost.word)
    (rt _ _ (MerkleBounds.const _) (MerkleBounds.const _))
  have eqB : B (fun P => (equalX P).bound) := by
    apply sqStage (rt _ _ _ _) testB <;> wire_size
  have vert : B (fun P => (vertical P).bound) := by
    apply sqStage (ThresholdBLSExtensionCost.program _ _) (sqStage (rt _ _ _ _) testB) <;> wire_size
  have z : B (fun P => (ThresholdBLSTwistAdd.tangentOrZero P).bound) := by
    apply ThresholdBLSCurveBudget.choice _ _ _ _ (ThresholdBLSExtensionCost.packet 4) vert _ (affine true)
    apply rt <;> wire_size
  have fin : B (fun P => (ThresholdBLSTwistAdd.finite P).bound) :=
    ThresholdBLSCurveBudget.choice _ _ _ _ (ThresholdBLSExtensionCost.packet 4) eqB z (affine false)
  have both := sqStage (a:=fun P => unpack P) (by apply rt <;> wire_size) fin
  unfold ThresholdBLSTwistAdd.machine
  dsimp only
  apply ThresholdBLSCurveBudget.choice
  · wire_size
  · apply rt <;> wire_size
  · apply ThresholdBLSCurveBudget.choice
    · wire_size
    · apply rt <;> wire_size
    · exact both
    · apply rt <;> wire_size
  · apply rt <;> wire_size

end Foundations.ThresholdBLSTwistBudget
