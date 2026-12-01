import Definitions.Def_Foundations_FDHSignatureExperiment

open Foundations FDHSignatureExperiment
open SigabaNeo Cslib ROM FDHWholeOracle

/-- The complete adaptive ROM signature forgery experiment equals eager execution on a single finite table, including generated keys, signing limits, freshness, and final verification. -/
theorem Foundations.FDHSignatureExperiment.completeExperiment (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (A : Machine 2) :
    ROMSignature.forgeExp h p i lim A=eager h (game i p lim A) := by sorry
