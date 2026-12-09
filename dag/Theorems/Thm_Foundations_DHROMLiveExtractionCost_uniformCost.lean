import Definitions.Def_Foundations_DHROMLiveExtractionCost

open Foundations DHROMLiveExtractionCost
open SigabaNeo SigabaNeo.Inline Cslib ROM DLog DHSigncryptionROM ROMKDF CacheEncoding
open DHROMLiveExtraction DHROMDecisionHash MerkleBounds
open Foundations.DHROMLiveExtractionCost

/-- At each fixed decision arity one polynomial bounds the compiled ROM extraction cost across all clients, hash parameters and terminal decoders. -/
theorem Foundations.DHROMLiveExtractionCost.uniformCost (k : ℕ) : ∃ K d : ℕ,∀ u : Args k,(machine u.h u.P u.A).cost≤K*(width u+1)^d := by sorry
