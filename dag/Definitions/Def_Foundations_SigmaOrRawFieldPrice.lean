import Definitions.Def_Foundations_SigmaOrRawShapePrice

namespace Foundations.SigmaOrRawOpenCost
open SigabaNeo ShamirRoot MerkleBounds
theorem timeCoord : Poly size (fun i => i.i.T) := linear (by intro i;unfold size SigmaOrRawIndex.size;omega)
theorem endPrice : Poly size (fun i => (last i).bound) :=
  SigmaOrRawGateCost.finish (z:=size) (n:=fun i => (flat i).bound) (t:=fun i => i.i.T) flatPrice timeCoord
end Foundations.SigmaOrRawOpenCost
