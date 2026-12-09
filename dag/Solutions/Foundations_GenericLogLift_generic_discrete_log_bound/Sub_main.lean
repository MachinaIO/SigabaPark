import Definitions.Def_Foundations_GenericLogLift

open Foundations SigabaNeo

theorem solution
    {q : ℕ} [Fact q.Prime] {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (e : ZMod q ↪ S) (T : ℕ) (coins : PMF (GenericLogLazy.Adv q S))
    (bounded : ∀ A ∈ coins.support, ∀ g u, (A g u).IsQueryBounded T) :
    (coins.bind (GenericLogLift.win e)) true ≤ (((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / q := by
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' A, coins A * ((((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / q) := by
      apply tsum_le_tsum
      intro A
      by_cases h : A ∈ coins.support
      · exact mul_le_mul_right (GenericLogLift.real_bound e A T (bounded A h)) _
      · simp [(PMF.apply_eq_zero_iff ..).mpr h]
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
