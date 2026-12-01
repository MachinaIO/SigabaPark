import Definitions.Def_Foundations_OkamotoPublicCheck

namespace Foundations.Okamoto.PublicCheck
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM ElGamalM.ElG NumberKit
open ChaumPedersen.Verify (payload payload_le payload_frame parse_raw)
open Sim (paramWord prefixLen prefix_eq)
variable (P : ZpParams) (p : SigmaProtocol.Params)
open Verify (parsedC parsedZ parsedA parsedB Tword Acc check_iff tailLen)

open Classical in
theorem _root_.solution (hv : P.Valid) (h y : ZMod P.q) (T c z : List Bool) (hc : SigmaProtocol.IsChal p c) :
    (machineV P p).run (encodeTuple [P.elt h.val,(model P hv h).yword y,T,c,z]) =
      PMF.pure (encodeTuple [[decide (Acc P hv h y T c z)]]) := by
  apply Foundations.Okamoto.PublicCheck.run_verify <;> assumption

end Foundations.Okamoto.PublicCheck
