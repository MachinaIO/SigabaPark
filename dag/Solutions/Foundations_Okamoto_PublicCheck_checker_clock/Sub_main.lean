import Definitions.Def_Foundations_OkamotoPublicCheck

namespace Foundations.Okamoto.PublicCheck
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM ElGamalM.ElG NumberKit
open ChaumPedersen.Verify (payload payload_le payload_frame parse_raw)
open Sim (paramWord prefixLen prefix_eq)
variable (P : ZpParams) (p : SigmaProtocol.Params)
open Verify (parsedC parsedZ parsedA parsedB Tword Acc check_iff tailLen)

theorem _root_.solution (hv : P.Valid)  :
    (machineV P p).cost ≤ (8018*420^4 + 1038*3^42*120000^2) * (P.width+p.secBits+p.chalLen+1)^4 := by
  apply Foundations.Okamoto.PublicCheck.cost_bound <;> assumption

end Foundations.Okamoto.PublicCheck
