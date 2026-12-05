import Definitions.Def_Foundations_ThresholdBLSSelection
import Definitions.Def_Foundations_ThresholdBLSRoster

/-! The first adversarial stage may choose the roster size, threshold and victim before receiving keys. -/
namespace Foundations.ThresholdBLSPrefix
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSOracle
open Probability.PMF
variable (P : Certified.Params) {M C : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

def chooseClient (first : ProbComp C) (B : C → W → ProbOracleComp Spec W) (pk : W) :
    ProbOracleComp Spec W := do
  let c ← ProbOracleComp.sample first
  B c pk

theorem mix (first : ProbComp C) (B : C → W → ProbOracleComp Spec W) (Q : ℕ) :
    ordinary P code Q (chooseClient first B)=(ProbComp.eval first).bind (fun c => ordinary P code Q (B c)) := by
  unfold ordinary chooseClient
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,PMF.map_bind,Function.comp_def]
  rw [PMF.bind_comm (ProbComp.eval first)]
  apply congrArg (PMF.bind _)
  funext a
  rw [PMF.bind_comm (ProbComp.eval first)]

theorem threshold (first : ProbComp C) (N : C → ℕ)
    (p : ∀ c,Cslib.Crypto.Protocols.SecretSharing.Shamir.Params (F P) (Fin (N c)))
    (sets : ∀ c,Finset (Fin (N c))) (denied : ∀ c,¬Cslib.Crypto.Protocols.SecretSharing.Shamir.authorized (p c) (sets c))
    (A : ∀ c,Client P (sets c)) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,ordinary P code Q B=(ProbComp.eval first).bind
      (fun c => game P code (ThresholdBLSShamir.matrix P (p c)) (fun ss => encodeTuple (List.ofFn ss)) (sets c) (A c) Q) := by
  choose B good using fun c => threshold_security P code (p c) (sets c) (denied c) (A c)
  exact ⟨chooseClient first B,fun Q => (mix P code first B Q).trans (by simp only [good])⟩

theorem accountable [Fintype C] (first : ProbComp C) (N t : C → ℕ) (v : ∀ c,Fin (N c))
    (A : ∀ c,ThresholdBLSIndependent.Client (Fin (N c)) M P) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,
      prob ((ProbComp.eval first).bind (fun c =>
        (Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind (fun H =>
        (uniformOfFintype (Fin (N c) → F P)).bind (fun a =>
          ThresholdBLSIndependent.frame P code (v c) (t c) Q (A c) a (field P ∘ H))))) (·=true) ≤
      prob (ordinary P code Q B) ThresholdBLSIndependent.success := by
  refine ⟨chooseClient first (fun c => ThresholdBLSIndependent.adversary P code (v c) (A c)),?_⟩
  intro Q
  rw [mix]
  unfold prob
  rw [toOuterMeasure_bind_toReal,toOuterMeasure_bind_toReal]
  apply Finset.sum_le_sum
  intro c _
  exact mul_le_mul_of_nonneg_left (ThresholdBLSRoster.averaged P code (v c) (t c) Q (A c)) ENNReal.toReal_nonneg

end Foundations.ThresholdBLSPrefix
