import Definitions.Def_Foundations_FDHCacheController

open Foundations SigabaNeo Cslib ROM FDHDynamicSlot FDHRuntimePhaseLaw FDHCacheCapacity FDHCacheController

/-- The compiled tape controller updates its unary capacity exactly when the adaptive host inserts a fresh root, and realizes the capped reply and private state. -/
theorem solution (B N : ℕ) (h : ROM.Params) (allow : Word → Bool) (f : Word → Word)
    (src y : Word) (q : Fin 2 × Word) (s : Store)
    (fit : ∀ r∈(FDHDynamicSlot.host h allow f y q s).support,(encodeTuple [observe r,FDHCacheController.record src y N s]).length≤B) :
    ((FDHDynamicSlot.host h allow f y q s).bind fun r =>
      (machine B).run (encodeTuple [observe r,FDHCacheController.record src y N s])) =
      (capped h allow f y N q s).map (fun r => encodeTuple [r.1,FDHCacheController.record src y N r.2]) := by
  exact FDHCacheController.joint B N h allow f src y q s fit
