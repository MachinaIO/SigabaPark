import Definitions.Def_Foundations_ThresholdFormulaDense

open Foundations SigabaNeo Cslib SigabaNeo.Tape.Prog GGMHM SigabaNeo.Lattices.Algo ThresholdFormulaSharing ThresholdFormulaMatrix ThresholdRuntimeMatrix ThresholdRuntimeMatrixCost Foundations.ThresholdFormulaDense
open scoped ENNReal

theorem solution {I : Type} {d q : ℕ} [Fact q.Prime] {f : Formula I d} {m k : ℕ} (w : ℕ) (js : Fin m ≃ Leaf f) (zs : Fin k ≃ Col f) :
    let ps := dense js zs
    let M := compiler w q d m (m*(k+1))
    M.run ((ps.map address).flatMap serial) = PMF.pure (ps.flatMap (fun p => toBits w (coeff (q := q) p).val)) ∧
    M.cost ≤ (KM+6*3^42*65*241)*(limit d m (m*(k+1))+
      (m*(k+1))*cellBudget w (d+1) m m (cap d m)+3)^2 := by
  exact Foundations.ThresholdFormulaDense.compile_full w js zs
