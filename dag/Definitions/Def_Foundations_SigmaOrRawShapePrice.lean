import Definitions.Def_Foundations_SigmaOrRawCallPrice

import Definitions.Def_Foundations_SigmaOrRawWireClock

namespace Foundations.SigmaOrRawOpenCost
open SigabaNeo ShamirRoot MerkleBounds SigmaOrRawOpening
theorem flatPrice : Poly size (fun i => (flat i).bound) :=
  SigmaOrRawWireClock.eval (z:=size) SigmaOrRawFields.fields (fun i => (prep i).bound) price
end Foundations.SigmaOrRawOpenCost
