import Definitions.Def_Foundations_ThresholdGSStrongWordClock
import Definitions.Def_Foundations_ThresholdGSFlatProofPort

/-! # Clocked word-level strong game with a native programmable share hash
The external GS ciphertext challenger handles its fixed ciphertext namespace.
A native simulator tape handles public share-hash queries. The source clock,
both stores, and the transcript are preserved for arbitrary programming. -/
namespace Foundations.ThresholdGSNamespaceClock
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong
open ThresholdGSProofNamespace ThresholdGSStrongWordClock
open DLog ROMProofQueryGame
variable {G : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]

/-- Concrete host-side simulator for the flat threshold share interface. -/
noncomputable def simulator (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B m n : ℕ) : Simulator :=
  {ThresholdGSNativeSimulator.simulator P p t B m n with proof := (ThresholdGSFlatProofPort.stage P hv p t B n).M}

theorem clocked (I : Suite G q) (H : Word → Word) (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params)
    (t B m n : ℕ) (pw : Word) (g pk : G) (bit : Bool) (decrypt : G → G)
    (code : G → Word) (parse : Word → Option G) (A : Machine 3) (x : Word)
    (ban : Finset Word) (s : Word) :
    let localH := Simulator.step (simulator P hv p t B m n).oracle pw
    let O := ThresholdGSStrongWordClock.ports (ordinary (suite I) (combined H localH) g pk bit decrypt) code parse
    let E := ThresholdGSStrongWordClock.ports (forward I H localH g pk bit decrypt) code parse
    (ThresholdOracleClock.machine A).runWith E x (ban,s) = A.runWith O x (ban,s) ∧
      OutQ.Halts (ThresholdOracleClock.machine A) E x (ban,s) ∧
      (ThresholdOracleClock.machine A).cost ≤ 2*(A.time+2)^2*A.cost := by
  intro localH O E
  refine ⟨?_,ThresholdOracleClock.halts A E x (ban,s),ThresholdOracleClock.cost _⟩
  rw [ThresholdOracleClock.law]
  simp only [O,E,ThresholdGSProofNamespace.ports]

end Foundations.ThresholdGSNamespaceClock
