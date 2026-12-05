import Definitions.Def_Foundations_FDHAdaptiveGuessLoss

open Foundations FDHAdaptiveGuessLoss
open SigabaNeo Cslib ROM FDHROM FDHAdaptiveGuess FDHAdaptiveSlotTrace FDHAdaptiveOrigin
open scoped ENNReal

/-- For a ROM client of external query budget Q plus one, one fixed image-only FDH simulator captures at least a one over Q plus one fraction of all accepted unsigned cached messages. -/
theorem solution {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (C : Client α) (Q : ℕ) (cap : C.IsCostBounded charge (Q+1)) (accept : Word → α → Bool) :
    ∃ j : Fin (Q+1), prob (ProbOracleComp.runWith (simulated h allowed f) C empty)
        (fun r => ∃ m, accept m r.1=true ∧ r.2.table.lookup m≠none ∧ m∉r.2.schemeLog) ≤
      (Q+1 : ℕ)*prob ((uniformWord h.outLen).bind fun x => atSlot h allowed f accept (some (f x)) C j empty) (·=true) := by
  exact FDHAdaptiveGuessLoss.bound h allowed f C Q cap accept
