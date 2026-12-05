import Definitions.Def_Foundations_GeneralLamportSingleton

open Foundations.GeneralLamport

theorem Foundations.GeneralLamport.empty_encoding_forgery :
    ∀ (n : ℕ), Free (emptyCode n) ∧ ∀ {X Y : Type} [DecidableEq Y] (f : X → Y) (xs : Table n X),
      valid (emptyCode n) f (emptyForge n X Y) xs = true := by
  sorry
