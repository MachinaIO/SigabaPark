import CslibFrontier.Probability.StatisticalDistance.CloseTo
import Definitions.Def_Foundations_ThresholdGSOracleSynchronization
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-! # Query-by-query error when a stateful programmable hash is synchronized
The repaired oracle keeps the simulator's next private state but returns the
fixed oracle answer. The probability of a wrong answer in the original step
therefore gives a local statistical loss, charged only to actual hash calls. -/
namespace Foundations.ThresholdGSHashRepair
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSOracleSynchronization Probability
open scoped ENNReal
variable {S : Type}

noncomputable def repair (H : Word → Word) (K : Word → StateT S PMF Word) (x : Word) (s : S) :=
  (K x s).map (fun r => (H x,r.2))

theorem repaired (H : Word → Word) (K : Word → StateT S PMF Word) :
    Faithful H (repair H K) (fun _ => True) := by
  intro x s _ r hr
  obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  exact ⟨rfl,trivial⟩

theorem simulateBudget {X α : Type} {R : X → Type} (O T : (z : X) → StateT S PMF (R z))
    (ε : ℝ≥0∞) (h : ∀ q s,CloseTo (O q s) (T q s) ε)
    (A : ProbOracleComp R α) (n : ℕ) (bound : A.IsQueryBounded n) (s : S) :
    CloseTo (ProbOracleComp.runWith O A s) (ProbOracleComp.runWith T A s) (n*ε) := by
  induction bound generalizing s with
  | pure a n => exact (CloseTo.refl _).mono zero_le
  | liftBind q k n _ ih =>
    cases q with
    | inl m =>
      change CloseTo (ProbOracleComp.runWith O (ProbOracleComp.sample (ProbComp.unifFin m) >>= k) s)
        (ProbOracleComp.runWith T (ProbOracleComp.sample (ProbComp.unifFin m) >>= k) s) _
      rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind]
      exact CloseTo.bind_right _ (fun a _ => ih a s)
    | inr x =>
      change CloseTo (ProbOracleComp.runWith O (ProbOracleComp.query x >>= k) s)
        (ProbOracleComp.runWith T (ProbOracleComp.query x >>= k) s) (((n+1 : ℕ) : ℝ≥0∞)*ε)
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rw [add_comm]
      exact (h x s).bind (fun r _ => ih r.1 r.2)

theorem hashBudget {α : Type} (H : Word → Word) (K : Word → StateT S PMF Word) (ε : ℝ≥0∞)
    (bad : ∀ x s, (K x s).toOuterMeasure {r | r.1 ≠ H x} ≤ ε)
    (P : Hash α) (n : ℕ) (cap : P.IsQueryBounded n) (s : S) :
    CloseTo (ProbOracleComp.runWith K P s) (ProbOracleComp.runWith (repair H K) P s) (n*ε) := by
  apply simulateBudget _ _ _ _ _ _ cap s
  intro x s
  intro E
  rw [repair,PMF.toOuterMeasure_map_apply]
  let F := (fun r : Word × S => (H x,r.2)) ⁻¹' E
  let B : Set (Word × S) := {r | r.1 ≠ H x}
  have sub : E ⊆ F ∪ B := by
    intro r hr
    by_cases eq : r.1 = H x
    · left;change (H x,r.2) ∈ E; simpa only [←eq] using hr
    · exact Or.inr eq
  exact ((K x s).toOuterMeasure.mono sub).trans ((MeasureTheory.measure_union_le (μ:=(K x s).toOuterMeasure) F B).trans (add_le_add le_rfl (bad x s)))

theorem portBudget {G : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]
    (I : Suite G q) (H : Word → Word) (K : Word → StateT S PMF Word) (g pk : G)
    (bit : Bool) (decrypt : G → G) (ε : ℝ≥0∞) (bad : ∀ x s, (K x s).toOuterMeasure {r | r.1 ≠ H x} ≤ ε)
    (D : ℕ) (pos : 1≤D) (ec : ∀ m d,(enc I g pk m d).IsQueryBounded D)
    (vc : ∀ ct d,(checkCT I ct d).IsQueryBounded D) (z : Query G) (st : Finset Word × S) :
    CloseTo (ThresholdGSSharedStrong.ordinary I K g pk bit decrypt z st)
      (ThresholdGSSharedStrong.ordinary I (repair H K) g pk bit decrypt z st) (D*ε) := by
  rcases st with ⟨ban,s⟩
  cases z with
  | inl x =>
    have h := hashBudget H K ε bad (ProbOracleComp.query x : Hash Word) D
      ((ProbOracleComp.IsQueryBounded.query x).mono pos) s
    rw [ProbOracleComp.runWith_query,ProbOracleComp.runWith_query] at h
    exact h.map fun r => (r.1,ban,r.2)
  | inr z => cases z with
    | inl ms =>
      rcases ms with ⟨m,m',d⟩
      simp only [ThresholdGSSharedStrong.ordinary];split
      · exact (hashBudget H K ε bad _ D (ec _ _) s).map _
      · exact (CloseTo.refl _).mono zero_le
    | inr cd =>
      rcases cd with ⟨ct,d⟩
      simp only [ThresholdGSSharedStrong.ordinary];split
      · exact (CloseTo.refl _).mono zero_le
      · exact (hashBudget H K ε bad _ D (vc _ _) s).map _

theorem adaptiveLoss {α G : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]
    (I : Suite G q) (H : Word → Word) (K : Word → StateT S PMF Word) (g pk : G)
    (bit : Bool) (decrypt : G → G) (ε : ℝ≥0∞) (bad : ∀ x s, (K x s).toOuterMeasure {r | r.1 ≠ H x} ≤ ε)
    (D : ℕ) (pos : 1≤D) (ec : ∀ m d,(enc I g pk m d).IsQueryBounded D)
    (vc : ∀ ct d,(checkCT I ct d).IsQueryBounded D)
    (A : ProbOracleComp (Repl G (Option G)) α) (Q : ℕ) (cap : A.IsQueryBounded Q) (ban : Finset Word) (s : S) :
    CloseTo ((ProbOracleComp.runWith (ThresholdGSSharedStrong.ordinary I K g pk bit decrypt) A (ban,s)).map
      (fun r => (r.1,r.2.1))) (ProbOracleComp.runWith (host I H g pk bit none (fun v => pure (some (decrypt v)))) A ban)
      (Q*(D*ε)) := by
  rw [← adaptive I H (repair H K) (fun _ => True) (repaired H K) g pk bit decrypt A ban s trivial]
  exact (simulateBudget _ _ _ (portBudget I H K g pk bit decrypt ε bad D pos ec vc) _ _ cap (ban,s)).map _

end Foundations.ThresholdGSHashRepair
