import Definitions.Def_Foundations_ThresholdGSNamespaceClock

open Foundations Foundations.ThresholdGSNamespaceClock
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong
open ThresholdGSProofNamespace ThresholdGSStrongWordClock
open DLog ROMProofQueryGame
variable {G : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]

theorem solution (I : Suite G q) (H : Word → Word) (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params)
    (t B m n : ℕ) (pw : Word) (g pk : G) (bit : Bool) (decrypt : G → G)
    (code : G → Word) (parse : Word → Option G) (A : Machine 3) (x : Word)
    (ban : Finset Word) (s : Word) :
    let localH := Simulator.step (simulator P hv p t B m n).oracle pw
    let O := ThresholdGSStrongWordClock.ports (ordinary (suite I) (combined H localH) g pk bit decrypt) code parse
    let E := ThresholdGSStrongWordClock.ports (forward I H localH g pk bit decrypt) code parse
    (ThresholdOracleClock.machine A).runWith E x (ban,s) = A.runWith O x (ban,s) ∧
      OutQ.Halts (ThresholdOracleClock.machine A) E x (ban,s) ∧
      (ThresholdOracleClock.machine A).cost ≤ 2*(A.time+2)^2*A.cost := by
  exact Foundations.ThresholdGSNamespaceClock.clocked I H P hv p t B m n pw g pk bit decrypt code parse A x ban s
