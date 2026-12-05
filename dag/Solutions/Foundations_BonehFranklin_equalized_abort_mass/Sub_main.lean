import Definitions.Def_Foundations_BonehFranklinAbort

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.Abort
open Cslib
variable {I : Type} [Fintype I] [DecidableEq I]

theorem solution (μ : PMF Bool) (Q : ℕ) (S : Finset I) (target : I)
    (fresh : target ∉ S) (cap : S.card≤Q) :
    (Probability.PMF.pi (fun _ : I ⊕ Fin Q => μ)).toOuterMeasure
      {f | ∀ i, f i ∈ BLSMarking.allowable (checked S Q) (.inl target) i} =
      μ true * (μ false)^Q := by
  apply Foundations.BonehFranklin.Abort.mass <;> assumption
