import Definitions.Def_Foundations_OPRFDHSenderTape

open Foundations Foundations.OPRFDHSenderTape
open SigabaNeo Cslib DLog DHM DHM.DHImpl SigabaNeo.Tape

theorem solution (P : ZpParams) (valid : P.Valid) (k v : ℕ) (hk : k<P.q) :
    (sender P).run (encodeTuple [KeyExchange.paramsWord ⟨0,0⟩,st P k,P.elt v]) =
      PMF.pure (encodeTuple [P.elt (k*v%P.q)]) := by
  exact Foundations.OPRFDHSenderTape.respond P valid k v hk
