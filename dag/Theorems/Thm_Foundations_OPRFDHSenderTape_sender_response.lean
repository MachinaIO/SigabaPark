import Definitions.Def_Foundations_OPRFDHSenderTape

namespace Foundations.OPRFDHSenderTape
open SigabaNeo Cslib DLog DHM DHM.DHImpl SigabaNeo.Tape

theorem sender_response (P : ZpParams) (valid : P.Valid) (k v : ℕ) (hk : k<P.q) :
    (sender P).run (encodeTuple [KeyExchange.paramsWord ⟨0,0⟩,st P k,P.elt v]) =
      PMF.pure (encodeTuple [P.elt (k*v%P.q)]) := by sorry

end Foundations.OPRFDHSenderTape
