import Definitions.Def_Foundations_FSReplayFailure

open Foundations SigabaNeo Cslib
open Foundations.ROM Foundations.FSMultiReplay Foundations.FSReplayFailure
open scoped ENNReal

theorem solution {S : Type} {m : ℕ} (ℓ n : ℕ) (first : PMF (Fin m → S × Reply))
    (prefixLaw : Fin m → PMF S) (resume : Fin m → S → Word → PMF (Option Word))
    (marginal : ∀ i, first.map (fun path => path i) =
      (prefixLaw i).bind fun s => (row ℓ (resume i s)).map fun r => (s,r)) :
    (joint ℓ n first resume).toOuterMeasure {v | ∃ i, v i=true} ≤
      m * ENNReal.ofReal (1/(2:ℝ)^ℓ+1/(n+1:ℝ)) := by
  exact FSReplayFailure.all_positions ℓ n first prefixLaw resume marginal
