import Definitions.Def_Foundations_FDHSignatureCost

open Foundations SigabaNeo Cslib ROM FDHSignatureImplementation FDHSignatureCost

/-- One polynomial bounds the summed time and description cost of the native key generator, ROM signer and deterministic verifier in the primitive machine costs and public parameter widths. -/
theorem Foundations.FDHSignatureCost.uniformHonest : ∃ K d : ℕ,∀ a : Data,ROMSignature.cost (impl a.h a.p a.tp a.t)≤K*(width a+1)^d := by sorry
