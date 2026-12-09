import Definitions.Def_Foundations_BonehBoyenSigningSetup

namespace Foundations.BonehBoyen.SigningSetup
open SigabaNeo Cslib Pairing PuncturedPoints RSAHashStages RSAHashWires ShamirRoot

theorem _root_.solution (P : CP) (d n : ℕ) (bb swap : Bool) (a δ : F P) (aux : ℕ) (cs : List (F P))
    (E : Evaluator P.val) (cap : n≤d) (len : cs.length=n+1) :
    (stage P d n bb swap cs δ E).M.run (SearchWrapper.fields P.val d a.val aux bb).flatten =
      PMF.pure (vk P bb swap a δ (evalPoly a cs)) :=
  Foundations.BonehBoyen.SigningSetup.run P d n bb swap a δ aux cs E cap len
end Foundations.BonehBoyen.SigningSetup
