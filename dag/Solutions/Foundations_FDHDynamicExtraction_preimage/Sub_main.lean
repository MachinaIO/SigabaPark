import Definitions.Def_Foundations_FDHDynamicExtraction

open Foundations FDHDynamicExtraction
open SigabaNeo Cslib ROM FDHROM FDHAdaptiveGuess FDHAdaptivePivot FDHTargetEmbedding
open FDHDynamicSlot FDHAdaptiveVerification FDHAdaptiveCacheView FDHAdaptiveSlot
open Foundations.FDHDynamicExtraction

/-- Every successful ROM verification in the dynamic-slot simulation puts an actual preimage of the supplied challenge in the machine output. -/
theorem solution (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y out : Word)
    (s : Store) (ok : Good s) (z : Result × Store)
    (hz : z∈(ProbOracleComp.runWith (FDHDynamicSlot.host h allow f y) (finish h allow f out) s).support)
    (win : score accepted z=true) : f (candidate out)=y := by
  exact FDHDynamicExtraction.output h allow f y out s ok z hz win
