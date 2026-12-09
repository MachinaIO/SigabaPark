import Definitions.Def_Foundations_FDHAdaptiveSlotTrace

open Foundations FDHAdaptiveSlotTrace
open SigabaNeo Cslib ROM FDHROM FDHAdaptivePivot FDHAdaptiveGuess

/-- An index in one common native signing/hash trace has exactly the score distribution obtained by planting the challenge image at that adaptive ROM position. -/
theorem solution {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (C : Client α) (s : State) (accept : Word → α → Bool) (j : ℕ) :
    (trace h allowed f C s).map (score accept j)=
      (uniformWord h.outLen).bind fun x => atSlot h allowed f accept (some (f x)) C j s := by
  exact FDHAdaptiveSlotTrace.planting h allowed f C s accept j
