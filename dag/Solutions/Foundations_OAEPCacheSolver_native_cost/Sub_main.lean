import Definitions.Def_Foundations_OAEPCacheSolver

namespace Foundations.OAEPCacheSolver
open SigabaNeo Cslib Cslib.Probability GGM ROM ROMKDF.CacheEncoding OAEPSnapshotSlot
open scoped ENNReal


theorem _root_.solution : ∃ K d : ℕ,∀ (g : Bool) (h : Params) (A : Machine 1) (i j a b : ℕ),
    i≤A.time → j≤A.time → (solver g (OAEPSnapshotMachine.machine h A) i j a b).cost≤
      K*(1+h.maxInput+h.outLen+A.cost+a+b)^d := by
  exact uniform

end Foundations.OAEPCacheSolver
