import Definitions.Def_Foundations_FDHAdaptiveCacheView

open Foundations FDHAdaptiveCacheView
open SigabaNeo Cslib ROM FDHROM FDHTargetEmbedding FDHAdaptiveSlot

/-- In the ROM, adaptive FDH signing and hash replies preserve every observation depending on cache lookups and both query histories, regardless of the order of the cached entries. -/
theorem solution {α β : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (C : ProbOracleComp (fun _ : Fin 2 × Word => Word) α) (score : α × State → β)
    (respect : ∀ a s t,Same s t → score (a,s)=score (a,t)) (s t : State) (eq : Same s t) :
    (ProbOracleComp.runWith (simulated h allowed f) C s).map score =
    (ProbOracleComp.runWith (simulated h allowed f) C t).map score := by
  exact FDHAdaptiveCacheView.continuation h allowed f C score respect s t eq
