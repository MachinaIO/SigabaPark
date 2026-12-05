import Definitions.Def_Foundations_FDHChallengeCost

open Foundations FDHChallengeCost
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog ROM MerkleBounds
open ROMKDF CacheEncoding FDHSharedCache FDHChallengeCache GGMHM GlueP ElGamalM

/-- A uniform polynomial charges the complete ROM cache seeded from the actual TDF challenge, the packet decoder and the entire two-port client. -/
theorem Foundations.FDHChallengeCost.uniformCacheCost : ∃ K d : ℕ,∀ a : Args,
    (packet a.h a.A a.input a.m a.V).cost≤K*(width a+1)^d := by sorry
