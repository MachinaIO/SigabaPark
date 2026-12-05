import Definitions.Def_Foundations_FDHRuntimePhase
import Definitions.Def_Foundations_ROMKDFCacheEncoding

/-! # Dynamic phase controller in the adaptive FDH inversion game
For any reachable planting phase, the controller's exact output law is
the projection of the two-port game onto the root cache and pivot state.
The private ROM histories can therefore be omitted from the inverter. -/
namespace Foundations.FDHRuntimePhaseLaw
open SigabaNeo Cslib ROM FDHROM FDHDynamicSlot FDHAdaptiveCacheView
open FDHRuntimePhase FDHTargetEmbedding FDHAdaptiveGuess ROMKDF.CacheEncoding
def observe (r : Word × Store) := pkt r.1 r.2.1 (cache r.2.2)
def request (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (q : Fin 2 × Word) (s : Store) (v : Word) :=
  let normal := draw h allow f q s.2 v
  source s.1 q.2 y normal.1 (cache s.2) (cache normal.2) (isPublic q) (decide (usable h q s.2))
theorem run (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (q : Fin 2 × Word) (s : Store) (ok : FDHDynamicExtraction.Good s) (B : ℕ)
    (fits : ∀ v∈(uniformWord h.outLen).support,(request h allow f y q s v).length≤B) :
    ((uniformWord h.outLen).bind fun v => (FDHRuntimePhase.machine B).run (request h allow f y q s v))=
      (FDHDynamicSlot.host h allow f y q s).map observe := by
  obtain ⟨p,s⟩ := s
  let normal := draw h allow f q s
  let proc := fun v => transition p q.2 y (normal v).1 (cache s) (cache (normal v).2) (isPublic q) (decide (usable h q s))
  have step : ((uniformWord h.outLen).bind fun v => (FDHRuntimePhase.machine B).run (request h allow f y q (p,s) v))=
      (uniformWord h.outLen).map proc := by
    rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro v hv
    exact FDHRuntimePhase.run _ _ _ _ _ _ _ _ _ (fits v hv)
  rw [step]
  have recordedCache (b : Bool) : cache (record b s q.2)=cache s := by cases b <;> rfl
  cases p with
  | failed =>
    rw [FDHDynamicSlot.host,PMF.pure_map]
    exact PMF.map_const ..
  | waiting j =>
    cases j with
    | zero =>
      by_cases u : usable h q s <;> simp [FDHDynamicSlot.host,u,proc,transition,observe,recordedCache] <;> exact PMF.map_const ..
    | succ j =>
      rw [FDHDynamicSlot.host,←drawLaw,PMF.map_comp,PMF.map_comp];rfl
  | planted m =>
    have absent : s.table.lookup m=none := ok m rfl
    by_cases hit : q.2=m
    · have recm (b : Bool) : cache (record b s m)=cache s := by cases b <;> rfl
      cases pub : isPublic q <;> by_cases accept : allow m <;>
        simp [FDHDynamicSlot.host,handler,hit,pub,accept,absent,proc,transition,observe,tag,recm] <;> exact PMF.map_const ..
    · simp only [FDHDynamicSlot.host,FDHTargetEmbedding.handler,if_neg hit,←drawLaw h allow f q s,PMF.map_comp]
      simp [proc,transition,hit,Function.comp_def,observe,tag,normal]
end Foundations.FDHRuntimePhaseLaw
