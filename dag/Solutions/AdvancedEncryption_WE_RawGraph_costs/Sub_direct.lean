import Definitions.Def_SerpentineRawRoles
open SigabaNeo SerpentinePrimary
theorem solution : (SerpentineAssembler.enc 1024).cost + (SerpentineRawReader.dec 1024).cost = 3527864226 ∧ 3527864226+767103070=2^32 := by decide
