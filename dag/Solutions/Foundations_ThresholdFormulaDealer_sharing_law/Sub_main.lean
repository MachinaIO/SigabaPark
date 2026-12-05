import Definitions.Def_Foundations_ThresholdFormulaDealer

open Foundations Foundations.ThresholdFormulaDealer ThresholdFormulaSharing ThresholdFormulaMatrix PrimeShamirWords PrimeShamirTapeSchemes Cslib SigabaNeo.Lattices.Algo
open scoped ENNReal

theorem solution {I : Type} {q d m k : ℕ} [Fact q.Prime] {f : Formula I d} {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (rows : Fin m ≃ Leaf f) (cols : Fin k ≃ Col f) (a : ZMod q) :
    (sharing w b (coeff (q := q) rows cols)).run (toBits w a.val) =
      (LinearSigma.draws q b k).map (fun r => pack w (fun i => ThresholdFormulaMatrix.eval f a (r ∘ cols.symm) (rows i))) := by
  exact ThresholdFormulaDealer.output hw b rows cols a
