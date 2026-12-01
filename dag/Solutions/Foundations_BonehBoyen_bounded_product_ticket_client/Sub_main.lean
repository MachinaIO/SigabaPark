import Definitions.Def_Foundations_BonehBoyenSelectiveTicketLoss

namespace Foundations.BonehBoyen.SelectiveTicketLoss
open SigabaNeo Cslib PuncturedPoints
open scoped ENNReal

theorem _root_.solution (P : CP) (hq : 3<P.val.q) (p : IBE.Params) (C : Selective.Components)
    (decode : Word → Option (F P)) (κ : F P) (b fake : Bool) (A : Machine 3) (t H k : ℕ)
    (I : Impl KDF.sig) (E : Evaluator P.val) (out : Word × SelectiveDispatch.State P) :
    (P.val.q : ℝ≥0∞)⁻¹ * (((BLSBoundedReduction.keep t)^(A.time+2)) *
      SelectiveKDF.matched P H k I fake κ (SelectiveKDF.client P p C decode κ b A) out) ≤
      ((KDF.challenge (SelectiveKDF.params P H k) I fake).bind (SelectiveKDF.onTicket
        (KDFGate.test P E κ) (fun x y key => SelectiveDispatch.client P p C decode κ b A x y key t))) (some out) :=
  Foundations.BonehBoyen.SelectiveTicketLoss.accepted P hq p C decode κ b fake A t H k I E out
end Foundations.BonehBoyen.SelectiveTicketLoss
