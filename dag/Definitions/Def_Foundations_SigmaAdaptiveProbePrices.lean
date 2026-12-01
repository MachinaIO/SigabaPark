import Definitions.Def_Foundations_SigmaAdaptiveProbeRules
import Definitions.Def_Foundations_SigmaAdaptiveProbe

import Definitions.Def_Foundations_SigmaOrRawClockRules

import Definitions.Def_Foundations_SigmaOrRawWireClock

namespace Foundations.SigmaAdaptiveProbeCost
open SigabaNeo Cslib IDCompiledCost MerkleBounds SigmaAdaptiveProbe ShamirRoot
theorem sourceP : Poly size (fun i => (source i).cost) := IDCompiledCost.compiled
theorem unpackP : Poly size (fun i => (SigmaAdaptiveProbe.unpack i).cost) :=
  SigmaAdaptiveProbeRules.decode (z:=size) (n:=fun i => (source i).cost) sourceP
theorem logP : Poly size (fun i => (log i).bound) :=
  SigmaOrRawWireClock.eval (z:=size) field (fun i => (SigmaAdaptiveProbe.unpack i).cost) unpackP
end Foundations.SigmaAdaptiveProbeCost
