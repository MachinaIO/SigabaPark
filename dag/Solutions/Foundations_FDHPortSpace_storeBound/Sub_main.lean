import Definitions.Def_Foundations_FDHPortSpace

open Foundations SigabaNeo Cslib ROM FDHDynamicSlot FDHPortSpace

/-- The encoded private store is bounded using the client-clock cache capacity, the digest width and the permitted query lengths. -/
theorem solution (h : ROM.Params) (N j U : ℕ) (s : Store) (ok : Good h N j s)
    (src y : Word) (u : src.length≤U) (img : y.length≤h.outLen) :
    (FDHCacheController.record src y N s).length≤cap h N j U := by
  exact FDHPortSpace.size h N j U s ok src y u img
