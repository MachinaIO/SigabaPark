import Definitions.Def_Foundations_SigmaAdaptiveProbePrices

namespace Foundations.SigmaAdaptiveProbeCost
open SigabaNeo Cslib IDCompiledCost MerkleBounds SigmaAdaptiveProbe ShamirRoot
noncomputable def endMachine (i : Arg) := (SigmaOrRawCount.stage (log i).bound i.r).M
noncomputable def project (i : Arg) := (log i).M.andThenLin (endMachine i)
noncomputable def decode (i : Arg) := (SigmaAdaptiveProbe.unpack i).andThenLin (project i)
theorem endP : Poly size (fun i => (endMachine i).cost) :=
  SigmaAdaptiveProbeRules.count (z:=size) (n:=fun i => (log i).bound) (r:=Arg.r) logP IDCompiledCost.pr
theorem projectP : Poly size (fun i => (project i).cost) :=
  SigmaOrRawClockRules.chain (z:=size) (fun i => (log i).M) endMachine (SigmaOrRawClockRules.stageCost (z:=size) log logP) endP
theorem decodeP : Poly size (fun i => (decode i).cost) :=
  SigmaOrRawClockRules.chain (z:=size) SigmaAdaptiveProbe.unpack project unpackP projectP
theorem uniform : ∃ K d : ℕ,∀ i : Arg,(SigmaAdaptiveProbe.machine i).cost≤K*(size i+1)^d := by
  exact SigmaOrRawClockRules.chain (z:=size) source decode sourceP decodeP
end Foundations.SigmaAdaptiveProbeCost
