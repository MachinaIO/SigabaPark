import Definitions.Def_Foundations_FSMultiReplay

open Foundations SigabaNeo Cslib
open Foundations.ROM Foundations.FSMultiReplay Cslib.OracleComp Cslib.Probability
open scoped ENNReal

theorem solution {m : ℕ} (ℓ : ℕ) (resume : Fin m → Word → PMF (Option Word))
    (original : Fin m → Word) (fuel : ℕ) :
    (evalWith (fun i => row ℓ (resume i)) (batch original fuel)).toOuterMeasure
      {r | ∃ i, r i=none} ≤
    ∑ i, ((row ℓ (resume i)).toOuterMeasure {r | r.2=none} + 1/2^ℓ)^fuel := by
  exact FSMultiReplay.miss ℓ resume original fuel
