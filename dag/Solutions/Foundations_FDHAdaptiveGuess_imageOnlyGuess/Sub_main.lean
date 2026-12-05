import Definitions.Def_Foundations_FDHAdaptiveGuess

open Foundations FDHAdaptiveGuess
open SigabaNeo Cslib ROM FDHROM FDHTargetEmbedding FDHAdaptivePivot

/-- A fixed adversarial request position can be used to plant the image of a uniform FDH root, preserving exactly the score on fresh public and subsequently unsigned ROM requests. -/
theorem solution {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (accept : Word → α → Bool) (C : Client α) (j : ℕ) (s : State) :
    atSlot h allowed f accept none C j s =
      (uniformWord h.outLen).bind fun x => atSlot h allowed f accept (some (f x)) C j s := by
  exact FDHAdaptiveGuess.exchange h allowed f accept C j s
