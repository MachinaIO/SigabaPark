import Definitions.Def_Foundations_FDHAdaptiveSlot

open Foundations FDHAdaptiveSlot
open SigabaNeo Cslib ROM FDHWholeOracle

/-- Sampling the fresh hash answer at an adaptive query slot in the full ROM signing experiment preserves the forgery outcome law. -/
theorem solution (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (A : Machine 2) (j : ℕ) :
    ((uniformWord h.outLen).bind (fun y => FDHAdaptiveSlot.run h y (FDHSignatureExperiment.game i p lim A) j empty)).map Prod.fst =
      ROMSignature.forgeExp h p i lim A := by
  exact FDHAdaptiveSlot.signature h p i lim A j
