import Definitions.Def_Foundations_ThresholdBLSPrefix

open Foundations
open Foundations.ThresholdBLSPrefix
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSOracle
open Probability.PMF
variable (P : Certified.Params) {M C : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

theorem solution [Fintype C] (first : ProbComp C) (N t : C → ℕ) (v : ∀ c,Fin (N c))
    (A : ∀ c,ThresholdBLSIndependent.Client (Fin (N c)) M P) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,
      prob ((ProbComp.eval first).bind (fun c =>
        (Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind (fun H =>
        (uniformOfFintype (Fin (N c) → F P)).bind (fun a =>
          ThresholdBLSIndependent.frame P code (v c) (t c) Q (A c) a (field P ∘ H))))) (·=true) ≤
      prob (ordinary P code Q B) ThresholdBLSIndependent.success := by
  apply Foundations.ThresholdBLSPrefix.accountable <;> assumption
