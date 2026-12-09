import Definitions.Def_Foundations_ThresholdDKGAggregate

open Foundations SigabaNeo Cslib Probability Cslib.Probability.PMF Foundations.ThresholdDKGAggregate
open scoped ENNReal

theorem solution {q k : ℕ} [Fact q.Prime] (b : ℕ) (μ : PMF (Fin k → ZMod q)) {α : Type}
    (finish : (Fin k → ZMod q) → PMF α) :
    CloseTo (μ.bind (fun c => (LinearSigma.draws q b k).bind (fun r => finish (r+c))))
      ((uniformOfFintype (Fin k → ZMod q)).bind finish) ((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  exact Foundations.ThresholdDKGAggregate.bounded_dealer b μ finish
