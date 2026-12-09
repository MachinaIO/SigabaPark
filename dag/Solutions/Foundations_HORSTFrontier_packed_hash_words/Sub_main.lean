import Definitions.Def_Foundations_HORSTFrontierSize

open Foundations Foundations.HORSTFrontier HORST

theorem solution {Y : Type} (d : ℕ) (P : Finset (Index d)) (hn : P.Nonempty)
    (a : Proof Y d (selection P)) :
    ((pack d (selection P) a).length:ℝ) ≤ P.card*Real.logb 2 ((2:ℝ)^d/P.card) := by
  exact Foundations.HORSTFrontier.logarithmic d P hn a
