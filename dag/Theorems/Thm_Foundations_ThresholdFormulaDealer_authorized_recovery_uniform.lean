import Definitions.Def_Foundations_ThresholdFormulaDealer

open Foundations Foundations.ThresholdFormulaDealer ThresholdFormulaSharing ThresholdFormulaMatrix PrimeShamirWords PrimeShamirTapeSchemes Cslib SigabaNeo.Lattices.Algo
open scoped ENNReal

theorem Foundations.ThresholdFormulaDealer.authorized_recovery_uniform {I : Type} {q d m k : ℕ} [Fact q.Prime] {f : Formula I d} {w n : ℕ} (hw : 2*q≤2^w) (hf : fits q f) (rows : Fin m ≃ Leaf f)
    (cols : Fin k ≃ Col f) (J : Set I) (hj : accepts J f) (e : Fin n ≃ visible rows J) :
    ∃ c : Fin n → ZMod q, (recovery w c).cost ≤
        1000000000000000000*(w*n+PrimeShamirTape.work w (w*n) 1 0+10)^3 ∧
      ∀ (a : ZMod q) (r : Fin k → ZMod q), (recovery w c).run (pack w (fun i => ThresholdFormulaMatrix.eval f a
        (r ∘ cols.symm) (rows (e i).val)))=PMF.pure (toBits w a.val) := by
  sorry
