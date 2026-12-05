import Definitions.Def_Foundations_SaltedPositiveROM

open Foundations Foundations.SaltedPositiveROM
open Cslib Cslib.Probability.PMF SaltedAdviceAmplification SaltedPreprocessingROM
open SaltedTrace (cover direct_product mixed perTrial plans)
variable {D S Y : Type} [Fintype D] [Fintype S] [Fintype Y]
  [Nonempty D] [Nonempty S] [Nonempty Y] [DecidableEq D] [DecidableEq S] [DecidableEq Y]

theorem solution (ell Q : ℕ) (hq : 1≤Q) (range : Fintype.card D ≤ Fintype.card Y)
    (off : (D × S → Y) → PMF (Fin ell → Bool)) (onl : (Fin ell → Bool) → Y → S → Online D S Y)
    (budget : ∀ l y s, (onl l y s).IsQueryBounded Q) :
    ((game ell off onl) true).toReal ≤
      20*((ell:ℝ)*Q/(Fintype.card S*Fintype.card D : ℝ)+Q/(Fintype.card D : ℝ)) := by
  exact Foundations.SaltedPositiveROM.positive ell Q hq range off onl budget
