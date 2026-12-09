import Definitions.Def_Foundations_FDHRuntimePhaseLaw

open Foundations FDHRuntimePhaseLaw
open SigabaNeo Cslib ROM FDHROM FDHDynamicSlot FDHAdaptiveCacheView
open FDHRuntimePhase FDHTargetEmbedding FDHAdaptiveGuess ROMKDF.CacheEncoding
open Foundations.FDHRuntimePhaseLaw

/-- Each run of the compiled countdown controller returns the exact projected adaptive FDH handler law on reachable stores, including repeated queries at the planted message. -/
theorem solution (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (q : Fin 2 × Word) (s : Store) (ok : FDHDynamicExtraction.Good s) (B : ℕ)
    (fits : ∀ v∈(uniformWord h.outLen).support,(request h allow f y q s v).length≤B) :
    ((uniformWord h.outLen).bind fun v => (FDHRuntimePhase.machine B).run (request h allow f y q s v))=
      (FDHDynamicSlot.host h allow f y q s).map observe := by
  exact FDHRuntimePhaseLaw.run h allow f y q s ok B fits
