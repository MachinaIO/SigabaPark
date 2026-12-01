import Definitions.Def_Foundations_BonehBoyenStrongTicketSigning

namespace Foundations.BonehBoyen.StrongTicketSigning
open SigabaNeo Cslib PuncturedPoints AdaptiveForgery

theorem _root_.solution (P : CP) (p : Signature.Params) (I : Impl Signature.sig) (d n Q : ℕ) (cs : List (F P))
    (a : F P) (aux : ℕ) (E : Evaluator P.val) (cap : n+1≤d) (len : cs.length=n+2) (A : Machine 1) :
    let pk := SigningSetup.vk P false false a 0 (evalPoly a cs)
    run P p I d n Q cs E A (SearchWrapper.fields P.val d a.val aux false).flatten =
      (A.runWith (oracle p Q (fun w => let m := TicketSigning.scalar P w
        PMF.pure (TicketSigning.sig P (sgSign a (evalPoly a cs) m (evalPoly m cs)))))
        (encodeTuple [Signature.paramsWord p,pk]) []).bind (verdict p I pk) :=
  Foundations.BonehBoyen.StrongTicketSigning.adaptive P p I d n Q cs a aux E cap len A
end Foundations.BonehBoyen.StrongTicketSigning
