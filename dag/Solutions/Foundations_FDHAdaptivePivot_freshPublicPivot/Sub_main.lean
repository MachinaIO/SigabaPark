import Definitions.Def_Foundations_FDHAdaptivePivot

open Foundations FDHAdaptivePivot
open SigabaNeo Cslib ROM FDHROM FDHTargetEmbedding FDHAdaptiveCacheView
open FDHAdaptiveSlot

/-- At a fresh adaptive ROM hash request, the preimage-sampled FDH experiment and the image-only pivot simulator have identical unsigned-message success indicators. -/
theorem solution {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (m : Word) (k : Word → ProbOracleComp (fun _ : Fin 2 × Word => Word) α) (s : State)
    (accept : α → Bool) (room : m.length≤h.maxInput) (fresh : s.table.lookup m=none) :
    (((simulated h allowed f (1,m) s).bind fun z =>
      ProbOracleComp.runWith (simulated h allowed f) (k z.1) z.2)).map (unsignedScore m accept) =
    (uniformWord h.outLen).bind fun x =>
      (ProbOracleComp.runWith (handler h allowed f m (f x) []) (k (f x)) (record true s m)).map
        (unsignedScore m accept) := by
  exact FDHAdaptivePivot.pivot h allowed f m k s accept room fresh
