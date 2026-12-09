import Definitions.Def_Foundations_RSAFDHUnblindCost

open Foundations RSAFDHUnblindCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo MerkleBounds RSAHashStages RSAHashWires

/-- The time plus description length of native RSA-FDH unit unblinding is polynomial in modulus width, with constants fixed before the width. -/
theorem Foundations.RSAFDHUnblindCost.uniformExtractionCost : ∃ K d : ℕ,∀ L : ℕ,(RSAFDHUnblind.machine L).cost≤K*(L+1)^d := by sorry
