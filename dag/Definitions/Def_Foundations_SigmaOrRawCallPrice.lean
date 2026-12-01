import Definitions.Def_Foundations_SigmaOrRawGateCost
import Definitions.Def_Foundations_SigmaOrRawPairCost
import Definitions.Def_Foundations_SigmaOrRawOpening

import Definitions.Def_Foundations_SigmaOrRawClockRules

namespace Foundations.SigmaOrRawOpenCost
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot MerkleBounds SigmaOrRawIndex SigmaOrRawOpening
open Yao.PrepWriter Cascade.PacketRoute
structure Args where
  i : SigmaOrRawIndex.Args
  M : Machine
def size (i : Args) := SigmaOrRawIndex.size i.i+i.M.cost
noncomputable def prep (i : Args) := prepare i.i i.M
noncomputable def flat (i : Args) := SigmaOrRawFields.fields.gate (prep i).bound
noncomputable def last (i : Args) := SigmaOrRawOpen.stage (flat i).bound i.i.T
theorem price : Poly size (fun i => (prep i).bound) := by
  have s : Poly size (fun i => SigmaOrRawIndex.size i.i) := linear (by intro i;unfold size;omega)
  have m : Poly size (fun i => i.M.cost) := linear (by intro i;unfold size;omega)
  have hp := SigmaOrRawClockRules.substitute (z:=size) (sz:=SigmaOrRawIndex.size)
    (fun j => (SigmaOrRawIndex.first j).bound) Args.i SigmaOrRawPairCost.prep s
  exact SigmaOrRawClockRules.invoke (z:=size) (fun i => SigmaOrRawIndex.first i.i) Args.M hp m
end Foundations.SigmaOrRawOpenCost
