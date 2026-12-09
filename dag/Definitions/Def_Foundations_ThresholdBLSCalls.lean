import Definitions.Def_Foundations_ThresholdBLSPrefix
import Definitions.Def_Foundations_ThresholdBLSQuota
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-! Uniform external-query bounds on every path, including malformed and rejected requests. -/
namespace Foundations.ThresholdBLSCalls
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSSecurity
variable (P : Certified.Params) {R I : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
variable (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)

theorem request (u r : R) (q : Fin 2 × W) : (translate P mat packet u r q).IsQueryBounded 2 := by
  unfold translate
  split
  · exact (ProbOracleComp.IsQueryBounded.query q).mono (by decide)
  · apply (ProbOracleComp.IsQueryBounded.query q).bind (m:=1)
    intro sig
    split
    · exact .pure _ _
    · exact (ProbOracleComp.IsQueryBounded.query (1,q.2)).bind (m:=0) (fun _ => .pure _ _)

theorem adaptive {Y : Type} (u r : R) (A : ProbOracleComp Spec Y) (n : ℕ) (bound : A.IsQueryBounded n) :
    (ProbOracleComp.simulate (translate P mat packet u r) A).IsQueryBounded (n+n) := by
  have two := bound.add bound
  unfold ProbOracleComp.simulate
  apply two.interpret
  intro q
  cases q with
  | inl k => exact OracleComp.IsCostBounded.query _
  | inr q => exact request P mat packet u r q

theorem reduction_cost (J : Finset I) (u : R) (A : Client P J) (n : ℕ)
    (bound : ∀ pk pub sec,(A pk pub sec).IsQueryBounded n) (pk : W) :
    (reduction P mat packet J u A pk).IsQueryBounded (n+n) := by
  unfold reduction
  simpa using (ProbOracleComp.IsQueryBounded.sample (spec:=Spec) (ProbComp.uniform R)).bind
    (fun r => adaptive P mat packet u r _ n (bound _ _ _))

variable {M C : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem span (first : ProbComp C) (sets : C → Finset I) (denied : ∀ c,¬ThresholdSpanSharing.accepts mat (sets c))
    (A : ∀ c,Client P (sets c)) (n : ℕ) (bound : ∀ c pk pub sec,(A c pk pub sec).IsQueryBounded n) :
    ∃ B : W → ProbOracleComp Spec W,(∀ pk,(B pk).IsQueryBounded (n+n)) ∧
      ∀ Q,ordinary P code Q B=(ProbComp.eval first).bind (fun c => game P code mat packet (sets c) (A c) Q) := by
  choose u hz using (fun c => ThresholdBLSEmbedding.hidden P mat (sets c) (denied c))
  let B := fun c => reduction P mat packet (sets c) (u c) (A c)
  refine ⟨ThresholdBLSPrefix.chooseClient first B,?_,?_⟩
  · intro pk
    simpa [ThresholdBLSPrefix.chooseClient,B] using (ProbOracleComp.IsQueryBounded.sample (spec:=Spec) first).bind
      (fun c => reduction_cost P mat packet (sets c) (u c) (A c) n (bound c) pk)
  · intro Q
    rw [ThresholdBLSPrefix.mix]
    simp only [B,reduction_law P code mat packet _ _ (hz _) _ Q]

theorem threshold (first : ProbComp C) (N : C → ℕ)
    (p : ∀ c,Cslib.Crypto.Protocols.SecretSharing.Shamir.Params (F P) (Fin (N c)))
    (sets : ∀ c,Finset (Fin (N c))) (denied : ∀ c,¬Cslib.Crypto.Protocols.SecretSharing.Shamir.authorized (p c) (sets c))
    (A : ∀ c,Client P (sets c)) (n : ℕ) (bound : ∀ c pk pub sec,(A c pk pub sec).IsQueryBounded n) :
    ∃ B : W → ProbOracleComp Spec W,(∀ pk,(B pk).IsQueryBounded (n+n)) ∧ ∀ Q,
      ordinary P code Q B=(ProbComp.eval first).bind (fun c => game P code (ThresholdBLSShamir.matrix P (p c))
        (fun ss => encodeTuple (List.ofFn ss)) (sets c) (A c) Q) := by
  choose u hz using (fun c => ThresholdBLSEmbedding.hidden P (ThresholdBLSShamir.matrix P (p c)) (sets c)
    (ThresholdBLSShamir.unqualified P (p c) (sets c) (denied c)))
  let B := fun c => reduction P (ThresholdBLSShamir.matrix P (p c)) (fun ss => encodeTuple (List.ofFn ss))
    (sets c) (u c) (A c)
  refine ⟨ThresholdBLSPrefix.chooseClient first B,?_,?_⟩
  · intro pk
    simpa only [ThresholdBLSPrefix.chooseClient,Nat.zero_add,B] using
      (ProbOracleComp.IsQueryBounded.sample (spec:=Spec) first).bind
        (fun c => reduction_cost P _ _ (sets c) (u c) (A c) n (bound c) pk)
  · intro Q
    rw [ThresholdBLSPrefix.mix]
    apply Probability.PMF.bind_congr_on_support
    intro c _
    exact reduction_law P code _ _ _ _ (hz c) _ Q

theorem accountable [Fintype C] (first : ProbComp C) (N t : C → ℕ) (v : ∀ c,Fin (N c))
    (A : ∀ c,ThresholdBLSIndependent.Client (Fin (N c)) M P) (n : ℕ)
    (bound : ∀ c pub sec,(A c pub sec).IsQueryBounded n) :
    ∃ B : W → ProbOracleComp Spec W,(∀ pk,(B pk).IsQueryBounded (n+1)) ∧ ∀ Q,
    prob ((ProbComp.eval first).bind (fun c =>
      (Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind (fun H =>
      (Probability.PMF.uniformOfFintype (Fin (N c) → F P)).bind (fun a =>
        ThresholdBLSIndependent.frame P code (v c) (t c) Q (A c) a (field P ∘ H))))) (·=true) ≤
      prob (ordinary P code Q B) (BLSMarking.eligible Q) := by
  refine ⟨ThresholdBLSPrefix.chooseClient first (fun c => ThresholdBLSIndependent.adversary P code (v c) (A c)),?_,?_⟩
  · intro pk
    unfold ThresholdBLSPrefix.chooseClient ThresholdBLSIndependent.adversary ThresholdBLSFraming.reduce
    apply ((ProbOracleComp.IsQueryBounded.sample (spec:=Spec) first).bind (m:=n+1) _).mono (by omega)
    intro c
    apply ((ProbOracleComp.IsQueryBounded.sample (spec:=Spec) _).bind (m:=n+1) _).mono (by omega)
    intro r
    apply (bound c _ _).bind
    rintro ⟨m,J,s⟩
    exact (ProbOracleComp.IsQueryBounded.query (1,code m)).bind (m:=0) (fun _ => .pure _ _)
  · intro Q
    rw [←ThresholdBLSQuota.fresh_event,ThresholdBLSPrefix.mix]
    unfold prob
    rw [Probability.PMF.toOuterMeasure_bind_toReal,Probability.PMF.toOuterMeasure_bind_toReal]
    apply Finset.sum_le_sum
    intro c _
    exact mul_le_mul_of_nonneg_left (ThresholdBLSRoster.averaged P code (v c) (t c) Q (A c)) ENNReal.toReal_nonneg

end Foundations.ThresholdBLSCalls
