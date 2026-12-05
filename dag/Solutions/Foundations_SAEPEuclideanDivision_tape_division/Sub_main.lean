import Definitions.Def_Foundations_SAEPEuclideanDivision

namespace Foundations.SAEPEuclideanDivision
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSATDF.MRProg RSATDF.InvModP


theorem _root_.solution (W x y : ℕ) (hx : x<2^W) (hy : y<2^W) (pos : 0<y) :
    run kernel (input W x y)=result W x y := by
  exact law W x y hx hy pos

end Foundations.SAEPEuclideanDivision
