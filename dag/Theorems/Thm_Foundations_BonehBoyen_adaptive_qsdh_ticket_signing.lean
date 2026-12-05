import Definitions.Def_Foundations_BonehBoyenTicketSigning

namespace Foundations.BonehBoyen.TicketSigning
open SigabaNeo SigabaNeo.Lattices.Algo Cslib PuncturedPoints AdaptiveForgery

theorem _root_.Foundations.BonehBoyen.adaptive_qsdh_ticket_signing (P : CP) (p : Signature.Params) (d : ℕ) (a b δ : F P) (us : List (F P)) (swap : Bool)
    (E : Evaluator P.val) (cap : us.length≤d) (good : -a∉us) (nz : δ≠0) (A : Machine 1) :
    ((ScheduleSetup.stage P d b δ us swap E).M.run (SlotQueue.rawWord P d a)).bind (run P p swap δ us.length A) =
      let h := b*ExceptionalSchedule.value us a
      let pk := SigningSetup.vk P true swap a δ h
      A.runWith (RootSchedule.reference p us swap a δ h (1:F P) (scalar P) (sig P)) (encodeTuple [Signature.paramsWord p,pk]) [] := by sorry
end Foundations.BonehBoyen.TicketSigning
