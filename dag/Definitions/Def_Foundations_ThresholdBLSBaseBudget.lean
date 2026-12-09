import Definitions.Def_Foundations_ThresholdBLSTwistBudget

/-! Width-polynomial bounds for all point cases of the base curve addition machine. -/
namespace Foundations.ThresholdBLSBaseBudget
open SigabaNeo SigabaNeo.Lattices.Algo Pairing MerkleBounds GQCost RSAHashWires RSAHashStages ShamirRoot
open CurveField CurveAffine CurvePoint CurveCase
open ThresholdBLSTwistBudget (B fieldWidth coordWidth)
abbrev C (P : Certified.Params) := P.val.curve

private theorem baseField : B (fun P => W (C P).p) := fieldWidth

private theorem liftP {f : ℕ → ℕ} (h : Poly W f) : B (fun P => f (C P).p) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun P => h (C P).p⟩

private theorem argP (n : ℕ) (a : Certified.Params → Arg) : B (fun P =>
    width (bytes (sizes (C P).p n)) (sizes (C P).p n) ((a P).expr (C P).p)) := by
  apply baseField.of_le
  intro P
  obtain ⟨b,i⟩ := a P
  cases b
  · simp [Arg.expr,width,AdditivePad.word,CurveField.W]
  · by_cases h : i<n <;> simp [Arg.expr,width,sizes,List.getElem?_replicate,h]

private theorem cons (n : ℕ) (o : Op) (a b : Certified.Params → Arg)
    (tail : Certified.Params → List Instr) (ih : B (fun P => (compile (C P).p (tail P) (n+1)).bound)) :
    B (fun P => (compile (C P).p (⟨o,a P,b P⟩ :: tail P) n).bound) := by
  apply sqStage _ ih
  apply sv _ _ _ (liftP (ThresholdBLSFieldCost.layout n)) _ (liftP (ThresholdBLSFieldCost.op o))
  have ha := argP n a
  have hb := argP n b
  have w := baseField
  fin_cases o <;> simp only [Op.arg,tuple,width,AdditivePad.word,length_toBits,List.length_nil]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

private theorem tangentCodeP : B (fun P => (compile (C P).p (tangentCode (C P)) 4).bound) := by
  unfold tangentCode
  repeat' apply cons
  exact liftP (ThresholdBLSFieldCost.program [] _)

private theorem pointWidth : B (fun P => CurvePoint.size (C P)) :=
  ((MerkleBounds.const 2).mul coordWidth).add (MerkleBounds.const 1)

private theorem subPoly {a b : Certified.Params → ℕ} (h : B a) : B (fun P => a P-b P) := h.of_le (fun _ => Nat.sub_le ..)
private theorem minPoly {a b : Certified.Params → ℕ} (h : B a) : B (fun P => min (a P) (b P)) := h.of_le (fun _ => Nat.min_le_left ..)

local macro "widths" : tactic => `(tactic|
  (simp [bytes,width,tuple,CurvePoint.layout,sizes,List.replicate_succ,unpackExpr,coords,pairExpr,
      point_len,Arg.expr,AdditivePad.word];
   with_reducible repeat' first | exact baseField | exact fieldWidth | exact coordWidth | exact pointWidth | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply subPoly | apply minPoly))

private theorem lessP (n : ℕ) (a b : Arg) : B (fun P => (less (C P).p n a b).bound) :=
  sqStage (rt _ _ (liftP (ThresholdBLSFieldCost.layout n)) ((argP n (fun _ => a)).add (argP n (fun _ => b))))
    (GQExtractCost.df true fieldWidth)

theorem addition : B (fun P => (CurvePoint.addition (C P)).bound) := by
  have ch : B (fun P => (chord (C P)).bound) := by
    apply sqStage _ (rt _ _ _ _)
    · unfold chordCode
      repeat' apply cons
      exact liftP (ThresholdBLSFieldCost.program [] _)
    · exact liftP (ThresholdBLSFieldCost.layout 14)
    · change B (fun P => width (bytes (sizes (C P).p 14)) (sizes (C P).p 14) (pairExpr (C P) 3 0));widths
  have tan : B (fun P => (tangent (C P)).bound) := by
    apply sqStage tangentCodeP (rt _ _ _ _)
    · exact liftP (ThresholdBLSFieldCost.layout 16)
    · change B (fun P => width (bytes (sizes (C P).p 16)) (sizes (C P).p 16) (pairExpr (C P) 3 0));widths
  have lay := liftP (ThresholdBLSFieldCost.layout 4)
  have v : B (fun P => (vertical (C P).p).bound) := by
    apply sqStage (sv _ _ _ lay _ (liftP (ThresholdBLSFieldCost.op Op.plus))) (lessP 5 _ _)
    change B (fun P => width (bytes (sizes (C P).p 4)) (sizes (C P).p 4) (.cat (.reg 3) (.reg 1)))
    widths
  have same : B (fun P => (sameX (C P)).bound) := by
    apply ThresholdBLSCurveBudget.choice _ _ _ _ lay v _ tan
    apply rt _ _ lay
    widths
  have aff : B (fun P => (affine (C P)).bound) :=
    ThresholdBLSCurveBudget.choice _ _ _ _ lay (lessP 4 _ _) ch
      (ThresholdBLSCurveBudget.choice _ _ _ _ lay (lessP 4 _ _) ch same)
  have both := sqStage (a:=fun P => unpackPoints (C P)) (by apply rt <;> widths) aff
  unfold CurvePoint.addition
  dsimp only
  apply ThresholdBLSCurveBudget.choice
  · widths
  · apply rt <;> widths
  · apply ThresholdBLSCurveBudget.choice
    · widths
    · apply rt <;> widths
    · exact both
    · apply rt <;> widths
  · apply rt <;> widths

end Foundations.ThresholdBLSBaseBudget
