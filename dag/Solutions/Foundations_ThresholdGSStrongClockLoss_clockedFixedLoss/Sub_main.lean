import Definitions.Def_Foundations_ThresholdGSStrongClockLoss

open Foundations Foundations.ThresholdGSStrongClockLoss
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdGSStrongWordClock Probability
open scoped ENNReal
variable {G S : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]

theorem solution (I : Suite G q) (H : Word → Word) (K : Word → StateT S PMF Word)
    (g pk : G) (bit : Bool) (decrypt : G → G) (ε : ℝ≥0∞)
    (bad : ∀ x s, (K x s).toOuterMeasure {r | r.1 ≠ H x} ≤ ε)
    (D : ℕ) (pos : 1≤D) (ec : ∀ m d,(enc I g pk m d).IsQueryBounded D)
    (vc : ∀ ct d,(checkCT I ct d).IsQueryBounded D)
    (code : G → Word) (parse : Word → Option G) (A : Machine 3) (x : Word)
    (ban : Finset Word) (s : S) :
    let O := ports (ordinary I K g pk bit decrypt) code parse
    let T := ports (host I H g pk bit none (fun v => pure (some (decrypt v)))) code parse
    CloseTo (((ThresholdOracleClock.machine A).runWith O x (ban,s)).map (fun r => (r.1,r.2.1)))
      (A.runWith T x ban) (A.time*(D*ε)) ∧ OutQ.Halts (ThresholdOracleClock.machine A) O x (ban,s) ∧
      (ThresholdOracleClock.machine A).cost ≤ 2*(A.time+2)^2*A.cost := by
  exact Foundations.ThresholdGSStrongClockLoss.loss I H K g pk bit decrypt ε bad D pos ec vc code parse A x ban s
