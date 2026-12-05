import Definitions.Def_Foundations_ThresholdRSAIntervalTape

open Foundations SigabaNeo Cslib SigabaNeo.Lattices.Algo Probability Cslib.Probability.PMF Foundations.ThresholdRSAIntervalTape
open scoped ENNReal

theorem solution {n : ℕ} [NeZero n] {w : ℕ} (hw : 2*(n^2)≤2^w) (b : ℕ) {α : Type} (finish : ℤ × ℤ → PMF α) :
    CloseTo (((machine n w b).run (toBits w 0)).bind (fun s => finish (decode w s)))
      ((uniformOfFintype (Fin 2 → ZMod (n^2))).bind (fun z => finish (offsets z)))
      (2*((n^2:ℕ):ℝ≥0∞)/2^b) := by
  exact Foundations.ThresholdRSAIntervalTape.experiment hw b finish
