import Definitions.Def_Foundations_SpongeBound
import Definitions.Def_Foundations_HashGameAverage
import Mathlib.Data.Nat.Choose.Cast

namespace Foundations.SpongeSampling
open Cslib Cslib.Probability Cslib.RandomPermutation Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Sponge
open scoped ENNReal
noncomputable def game {r c v : ℕ} (hv : v ≤ r) (k : ℕ) (a : Program (State r c) Messages) :=
  (PMF.uniformOfFintype (Equiv.Perm (State r c))).map (indicator {π | collision π a hv k})

theorem security {r c v : ℕ} (hr : 0 < r) (hv : v ≤ r) (k Q : ℕ)
    (coins : PMF (Program (State r c) Messages)) (hq : ∀ a ∈ coins.support, IsQueryBounded (check a) Q) :
    ((coins.bind (game hv k)) true).toReal ≤
      (Q : ℝ)*(Q-1)/(2^v) + (Q : ℝ)*(Q+1)/(2^c) := by
  have hq' : 0 ≤ (Q : ℝ)*((Q : ℝ)-1) := by cases Q <;> push_cast <;> nlinarith
  apply HashGameAverage.real_le _ _ _ _ (by positivity)
  intro a ha
  have h := probability hr hv k Q a (hq a ha)
  have hreal := ENNReal.toReal_mono (by finiteness) h
  have he : game hv k a true = (PMF.uniformOfFintype (Equiv.Perm (State r c))).toOuterMeasure
      {π | collision π a hv k} := by
    unfold game
    rw [← PMF.bind_pure_comp]
    apply event_law
  rw [he]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,
    Nat.cast_add,Nat.cast_choose_two] at hreal
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  simp only [ENNReal.toReal_natCast,Nat.cast_choose_two] at hreal
  have hden : (2:ℝ)^v ≤ 2^r*2^c := by
    calc (2:ℝ)^v ≤ 2^r := pow_le_pow_right₀ (by norm_num) hv
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hs := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^v) hden
  simp only [one_div] at hs
  have hterm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (Q.choose 2 : ℝ))
  rw [Nat.cast_choose_two] at hterm
  have hc : 0 ≤ ((Q : ℝ)*((Q:ℝ)+1))*(2^c : ℝ)⁻¹ := by positivity
  simp only [div_eq_mul_inv] at hreal hterm ⊢
  nlinarith
end Foundations.SpongeSampling
