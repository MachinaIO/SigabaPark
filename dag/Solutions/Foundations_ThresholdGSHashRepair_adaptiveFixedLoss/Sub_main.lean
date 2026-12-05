import Definitions.Def_Foundations_ThresholdGSHashRepair

open Foundations Foundations.ThresholdGSHashRepair
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSOracleSynchronization Probability
open scoped ENNReal
variable {S : Type}

theorem solution {α G : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]
    (I : Suite G q) (H : Word → Word) (K : Word → StateT S PMF Word) (g pk : G)
    (bit : Bool) (decrypt : G → G) (ε : ℝ≥0∞) (bad : ∀ x s, (K x s).toOuterMeasure {r | r.1 ≠ H x} ≤ ε)
    (D : ℕ) (pos : 1≤D) (ec : ∀ m d,(enc I g pk m d).IsQueryBounded D)
    (vc : ∀ ct d,(checkCT I ct d).IsQueryBounded D)
    (A : ProbOracleComp (Repl G (Option G)) α) (Q : ℕ) (cap : A.IsQueryBounded Q) (ban : Finset Word) (s : S) :
    CloseTo ((ProbOracleComp.runWith (ThresholdGSSharedStrong.ordinary I K g pk bit decrypt) A (ban,s)).map
      (fun r => (r.1,r.2.1))) (ProbOracleComp.runWith (host I H g pk bit none (fun v => pure (some (decrypt v)))) A ban)
      (Q*(D*ε)) := by
  exact Foundations.ThresholdGSHashRepair.adaptiveLoss I H K g pk bit decrypt ε bad D pos ec vc A Q cap ban s
