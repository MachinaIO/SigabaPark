import Definitions.Def_Foundations_ThresholdBLSCalls

open Foundations
open Foundations.ThresholdBLSCalls
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSSecurity
variable (P : Certified.Params) {R I : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
variable (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)
variable {M C : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem solution [Fintype C] (first : ProbComp C) (N t : C → ℕ) (v : ∀ c,Fin (N c))
    (A : ∀ c,ThresholdBLSIndependent.Client (Fin (N c)) M P) (n : ℕ)
    (bound : ∀ c pub sec,(A c pub sec).IsQueryBounded n) :
    ∃ B : W → ProbOracleComp Spec W,(∀ pk,(B pk).IsQueryBounded (n+1)) ∧ ∀ Q,
    prob ((ProbComp.eval first).bind (fun c =>
      (Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind (fun H =>
      (Probability.PMF.uniformOfFintype (Fin (N c) → F P)).bind (fun a =>
        ThresholdBLSIndependent.frame P code (v c) (t c) Q (A c) a (field P ∘ H))))) (·=true) ≤
      prob (ordinary P code Q B) (BLSMarking.eligible Q) := by
  apply Foundations.ThresholdBLSCalls.accountable <;> assumption
