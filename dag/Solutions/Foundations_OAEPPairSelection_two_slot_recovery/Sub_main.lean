import Definitions.Def_Foundations_OAEPPairSelection

namespace Foundations.OAEPPairSelection
open SigabaNeo Cslib Cslib.Probability ROM
open scoped ENNReal


theorem _root_.solution (g : Bool) (B : Machine) (μ : PMF (Word × Word)) (snap : Word → PMF Snapshot)
    (records : ∀ input,B.run input=(snap input).map pack) (Q : ℕ)
    (budget : ∀ z∈μ.support,∀ s∈(snap z.1).support,s.seeds.length≤Q ∧ s.masks.length≤Q) :
    ∃ i≤Q,∃ j≤Q,
      (μ.bind fun z => (snap z.1).map (z.2,·)).toOuterMeasure {p | represented g p.1 p.2} ≤
      ((Q+1:ℕ):ℝ≥0∞)^2 *
        (μ.bind fun z => ((solver g B i j).run z.1).map (z.2,·)).toOuterMeasure {p | p.2=p.1} := by
  exact extraction g B μ snap records Q budget

end Foundations.OAEPPairSelection
