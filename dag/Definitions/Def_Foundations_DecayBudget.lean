import Definitions.Def_Foundations_Game

/-!
# Concrete bounds for negligible quantities

Boneh–Shoup v0.6, Fact 2.6 and Theorem 2.11. One bit pays for adding two errors;
s bits pay for multiplying by a factor at most 2^s. For the limit criterion the
bound is expressed with a requested bit precision and an arbitrary real degree.
-/

namespace Foundations.DecayBudget

open Filter
open scoped Topology

theorem composition (bits s u : ℕ) (e f Q R : ℝ) (he : |e| ≤ 1/2^(bits+1 : ℕ))
    (hf : |f| ≤ 1/2^(bits+1 : ℕ)) (hQ : |Q| ≤ 2^s) (hR : |R| ≤ 2^u)
    (hs : |e| ≤ 1/2^(bits+s : ℕ)) :
    |e+f| ≤ 1/2^bits ∧ |Q+R| ≤ 2^(max s u + 1) ∧ |Q*R| ≤ 2^(s+u) ∧
    |Q*e| ≤ 1/2^bits := by
  refine ⟨(abs_add_le ..).trans ?_,(abs_add_le ..).trans ?_,?_,?_⟩
  · rw [pow_succ] at he hf
    calc |e| + |f| ≤ 1/(2^bits*2) + 1/(2^bits*2) := add_le_add he hf
      _ = _ := by ring
  · have h₁ : (2:ℝ)^s ≤ 2^(max s u) := pow_le_pow_right₀ (by norm_num) (le_max_left ..)
    have h₂ : (2:ℝ)^u ≤ 2^(max s u) := pow_le_pow_right₀ (by norm_num) (le_max_right ..)
    rw [pow_succ]
    linarith
  · rw [abs_mul,pow_add]
    exact mul_le_mul hQ hR (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    calc |Q| * |e| ≤ 2^s*(1/2^(bits+s)) := mul_le_mul hQ hs (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp

def Small (f : ℕ → ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop, |f n| * (n : ℝ)^d < 1

theorem precision (f : ℕ → ℝ) (d : ℝ) (bits : ℕ) (h : Small f) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, |f n| * (n : ℝ)^d < 1 / 2^bits := by
  filter_upwards [h (d+1) (by linarith), eventually_ge_atTop (2^bits : ℕ)] with n hn hb
  have hb' : (2:ℝ)^bits ≤ n := by exact_mod_cast hb
  have hn' : (0:ℝ)<n := lt_of_lt_of_le (by positivity) hb'
  rw [Real.rpow_add hn', Real.rpow_one, ← mul_assoc] at hn
  apply (lt_div_iff₀ (by positivity)).2
  exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_lt hn

theorem limit_criterion (f : ℕ → ℝ) :
    Small f ↔ ∀ d : ℝ, 0 < d → Tendsto (fun n : ℕ => f n * (n : ℝ)^d) atTop (𝓝 0) := by
  constructor
  · intro h d hd
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
    filter_upwards [precision f d b h hd] with n hn
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact hn.trans (by simpa [div_pow] using hb)
  · intro h d hd
    have he := (Metric.tendsto_nhds.mp (h d hd)) 1 (by norm_num)
    filter_upwards [he] with n hn
    simpa [Real.dist_eq, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) d)] using hn

end Foundations.DecayBudget
