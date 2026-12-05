import Definitions.Def_Foundations_FDHCacheCapacity

open Foundations SigabaNeo Cslib ROM FDHDynamicSlot FDHCacheCapacity

/-- Stopping insertions one entry above the clock preserves the entire two-port ROM execution on generated challenges. -/
theorem solution (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (j : ℕ) (A : Machine 2) (input : Word) :
    A.runWith (capped h allow f y (A.time+1)) input (.waiting j,empty) =
    A.runWith (FDHDynamicSlot.host h allow f y) input (.waiting j,empty) := by
  exact FDHCacheCapacity.execution h allow f y j A input
