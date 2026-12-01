import Definitions.Def_Foundations_SAEPBlindedPredictions

namespace Foundations.SAEPBlindedPredictions
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ROM
open GGMHM GlueP ShamirRoot RSAHashStages RSAHashWires MerkleBounds SAEPBlindedImages


theorem _root_.solution (w E n y u v e : ℕ) (hn : n<2^w) (hy : y<n) (hu : u<n) (hv : v<n) (he : e<2^E)
    (P : Machine) :
    (machine w E P).run (encodeTuple (words w E n y u v e)) =
      (P.run (input w n (y*u^e%n))).bind fun r =>
        (P.run (input w n (y*v^e%n))).map fun s => encodeTuple [s,r,ctx w E n y u v e] := by
  exact law w E n y u v e hn hy hu hv he P

end Foundations.SAEPBlindedPredictions
