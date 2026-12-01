import Definitions.Def_Foundations_RSAFDHRuntimeCache

open Foundations RSAFDHRuntimeCache
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM Turing
open FSCacheTape IDHostCircuit FDHRuntimeWires MerkleBounds

/-- A single polynomial bounds runtime memoization in the input, cache, and sampler description and time bounds. -/
theorem Foundations.RSAFDHRuntimeCache.cacheCost : ∃ K d : ℕ,∀ x : Price,(memo x.M x.count x.words x.inputSize).cost≤K*(measure x+1)^d := by sorry
