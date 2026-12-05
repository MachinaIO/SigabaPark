import Definitions.Def_Foundations_BonehBoyenSelectiveDispatch
import Definitions.Def_Foundations_BonehBoyenKDFGate

/-! The graph gate acts on the native product ticket before the physical
adaptive client sees the correlated header and supplied cipher key. -/
namespace Foundations.BonehBoyen.SelectiveTicketLoss
open SigabaNeo Cslib PuncturedPoints
open scoped ENNReal
private theorem bindCommon {α β : Type} {c : ℝ≥0∞} (D : PMF α) {f g : α → PMF β}
    (h : ∀ x,BLSOnlineLoss.Dominates c (f x) (g x)) :
    BLSOnlineLoss.Dominates c (D.bind f) (D.bind g) := by
  simpa only [one_mul] using BLSOnlineLoss.bind (BLSOnlineLoss.same 1 le_rfl D) h

theorem accepted (P : CP) (hq : 3<P.val.q) (p : IBE.Params) (C : Selective.Components)
    (decode : Word → Option (F P)) (κ : F P) (b fake : Bool) (A : Machine 3) (t H k : ℕ)
    (I : Impl KDF.sig) (E : Evaluator P.val) (out : Word × SelectiveDispatch.State P) :
    (P.val.q : ℝ≥0∞)⁻¹ * (((BLSBoundedReduction.keep t)^(A.time+2)) *
      SelectiveKDF.matched P H k I fake κ (SelectiveKDF.client P p C decode κ b A) out) ≤
      ((KDF.challenge (SelectiveKDF.params P H k) I fake).bind (SelectiveKDF.onTicket
        (KDFGate.test P E κ) (fun x y key => SelectiveDispatch.client P p C decode κ b A x y key t))) (some out) := by
  rw [SelectiveKDF.mass P H k I fake (KDFGate.public_injective P) (KDFGate.target_injective P)
    κ _ (KDFGate.law P E κ)]
  apply mul_le_mul_right
  have h : BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^(A.time+2))
      (SelectiveKDF.matched P H k I fake κ (SelectiveKDF.client P p C decode κ b A))
      (SelectiveKDF.matched P H k I fake κ (fun x y key => SelectiveDispatch.client P p C decode κ b A x y key t)) := by
    apply bindCommon
    intro r
    apply bindCommon
    exact fun key => SelectiveDispatch.setup P hq p C decode κ b A _ _ key t
  exact h out
end Foundations.BonehBoyen.SelectiveTicketLoss
