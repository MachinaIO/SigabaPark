import Definitions.Def_Foundations_GeneralLamportSingleton

open Foundations.GeneralLamport

theorem solution :
    ∀ (n : ℕ), Free (emptyCode n) ∧ ∀ {X Y : Type} [DecidableEq Y] (f : X → Y) (xs : Table n X),
      valid (emptyCode n) f (emptyForge n X Y) xs = true := by
  exact fun n => ⟨empty_free n,fun f xs => empty_wins f xs⟩
