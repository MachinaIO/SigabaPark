import Definitions.Def_Foundations_ThresholdBLSSecurity

/-! The adversary selects the initial coalition and keeps its auxiliary state.
The ordinary challenger supplies only its encoded public key. -/
namespace Foundations.ThresholdBLSSelection
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSSecurity ThresholdBLSEmbedding
variable (P : Certified.Params) {R I M C : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
variable [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem select (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)
    (first : ProbComp C) (J : C → Finset I) (unauthorized : ∀ c,¬ThresholdSpanSharing.accepts mat (J c))
    (A : ∀ c,Client P (J c)) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,
      ordinary P code Q B=(ProbComp.eval first).bind (fun c => game P code mat packet (J c) (A c) Q) := by
  classical
  choose B good using (fun c => span_security P code mat packet (J c) (unauthorized c) (A c))
  refine ⟨fun pk => do let c ← ProbOracleComp.sample (spec:=Spec) first; B c pk,?_⟩
  intro Q
  simp_rw [←good _ Q]
  unfold ordinary
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,PMF.map_bind,Function.comp_def]
  rw [PMF.bind_comm (ProbComp.eval first)]
  apply congrArg (PMF.bind _)
  funext a
  rw [PMF.bind_comm (ProbComp.eval first)]

abbrev Row {N : ℕ} (d : Fin N → ℕ) := Σ i,Fin (d i)
def grouped {N : ℕ} (d : Fin N → ℕ) (ss : Row d → W) : W :=
  encodeTuple (List.ofFn fun i : Fin N => encodeTuple (List.ofFn fun j : Fin (d i) => ss ⟨i,j⟩))

theorem access {N : ℕ} (d : Fin N → ℕ) (mat : Row d → ThresholdSpanSharing.Form (F P) R)
    (first : ProbComp C) (sets : C → Finset (Fin N))
    (denied : ∀ c,¬ThresholdSpanSharing.accepts mat (ThresholdBLSSpan.rows Sigma.fst (sets c)))
    (A : ∀ c, Client P (ThresholdBLSSpan.rows (I:=Row d) Sigma.fst (sets c))) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,ordinary P code Q B=(ProbComp.eval first).bind
      (fun c => game P code mat (grouped d) (ThresholdBLSSpan.rows Sigma.fst (sets c)) (A c) Q) :=
  select P code mat (grouped d) first _ denied A

theorem shamir {N : ℕ} (p : Cslib.Crypto.Protocols.SecretSharing.Shamir.Params (F P) (Fin N))
    (first : ProbComp C) (sets : C → Finset (Fin N))
    (denied : ∀ c,¬Cslib.Crypto.Protocols.SecretSharing.Shamir.authorized p (sets c))
    (A : ∀ c,Client P (sets c)) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,ordinary P code Q B=(ProbComp.eval first).bind
      (fun c => game P code (ThresholdBLSShamir.matrix P p) (fun ss => encodeTuple (List.ofFn ss)) (sets c) (A c) Q) :=
  select P code _ _ first sets (fun c => ThresholdBLSShamir.unqualified P p _ (denied c)) A

theorem ordinary_machine (A : Machine 2) (Q : ℕ) :
    ordinary P code Q (A.machine.runOracle A.time)=BLSForgery.experiment P code Q A := by
  unfold ordinary BLSForgery.experiment
  congr 1

end Foundations.ThresholdBLSSelection
