import Definitions.Def_Foundations_SAEPBlindedImages

namespace Foundations.SAEPBlindedImages
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires MerkleBounds


theorem _root_.solution (w E n y u v e : ℕ) (hn : n<2^w) (hy : y<n) (hu : u<n) (hv : v<n) (he : e<2^E) :
    (driver w E).M.run (encodeTuple (words w E n y u v e)) =
      PMF.pure (encodeTuple (toBits w (y*v^e%n)::toBits w (y*u^e%n)::words w E n y u v e)) := by
  exact execution w E n y u v e hn hy hu hv he

end Foundations.SAEPBlindedImages
