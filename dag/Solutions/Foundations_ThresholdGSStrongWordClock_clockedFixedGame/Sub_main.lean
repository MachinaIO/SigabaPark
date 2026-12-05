import Definitions.Def_Foundations_ThresholdGSStrongWordClock

open Foundations Foundations.ThresholdGSStrongWordClock
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdGSOracleSynchronization
variable {G S : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]

theorem solution (I : Suite G q) (H : Word → Word) (K : Word → StateT S PMF Word) (inv : S → Prop)
    (ok : Faithful H K inv) (g pk : G) (bit : Bool) (decrypt : G → G)
    (code : G → Word) (parse : Word → Option G) (A : Machine 3) (x : Word) (ban : Finset Word)
    (s : S) (hs : inv s) :
    let O := ports (ordinary I K g pk bit decrypt) code parse
    let T := ports (host I H g pk bit none (fun v => pure (some (decrypt v)))) code parse
    ((ThresholdOracleClock.machine A).runWith O x (ban,s)).map (fun r => (r.1,r.2.1)) =
      A.runWith T x ban ∧ OutQ.Halts (ThresholdOracleClock.machine A) O x (ban,s) ∧
      (ThresholdOracleClock.machine A).cost ≤ 2*(A.time+2)^2*A.cost := by
  exact Foundations.ThresholdGSStrongWordClock.clocked I H K inv ok g pk bit decrypt code parse A x ban s hs
