import Definitions.Def_Foundations_ThresholdGSStrongWordClock
import Definitions.Def_Foundations_ThresholdGSHashRepair
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-! # Programming loss for an actual three-port GS strong-CCA machine
The adversary's own clock bounds its number of requests. Ciphertext generation
and validation each have a separate hash-call budget. The finite control
countdown forces return on timeout and carries an explicit description bound. -/
namespace Foundations.ThresholdGSStrongClockLoss
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdGSStrongWordClock Probability
open scoped ENNReal
variable {G S : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]

theorem one (code : G → Word) (parse : Word → Option G) (z : Fin 3 × Word) :
    (request code parse z).IsQueryBounded 1 := by
  rcases z with ⟨o,w⟩
  by_cases h : o=0
  · simp only [request,h,ite_true]
    exact ProbOracleComp.IsQueryBounded.query (spec:=Repl G (Option G)) (.inl w)
  · by_cases h' : o=1
    · simp only [request,h,h',ite_false,ite_true]
      generalize decodeArgs 3 w=t
      cases t with
      | none => exact .pure _ _
      | some ws =>
        rcases ws with _|⟨m,_|⟨n,_|⟨d,_|⟨a,as⟩⟩⟩⟩ <;> first | exact .pure _ _ | exact (ProbOracleComp.IsQueryBounded.query _).bind (fun _ => .pure _ 0)
    · simp only [request,h,h',ite_false]
      generalize decodeArgs 5 w=t
      cases t with
      | none => exact .pure _ _
      | some ws =>
        rcases ws with _|⟨v,_|⟨e,_|⟨u,_|⟨p,_|⟨d,_|⟨a,as⟩⟩⟩⟩⟩⟩ <;> try exact .pure _ _
        cases hv : parse v <;> cases hu : parse u <;> simp only [hv,hu] <;>
          first | exact .pure _ _ | exact (ProbOracleComp.IsQueryBounded.query _).bind (fun _ => .pure _ 0)

theorem loss (I : Suite G q) (H : Word → Word) (K : Word → StateT S PMF Word)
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
  intro O T
  refine ⟨?_,ThresholdOracleClock.halts A O x (ban,s),ThresholdOracleClock.cost _⟩
  rw [ThresholdOracleClock.law]
  have h := ThresholdGSHashRepair.adaptiveLoss I H K g pk bit decrypt ε bad D pos ec vc
    (ProbOracleComp.simulate (request code parse) (A.machine.runOracle A.time x)) A.time
    (ProbOracleComp.IsQueryBounded.simulate (one code parse) (A.machine.query_bounds_runOracle A.time x).1) ban s
  simp only [ProbOracleComp.runWith_simulate] at h
  unfold O T Machine.runWith ports
  exact h

end Foundations.ThresholdGSStrongClockLoss
