import Definitions.Def_Foundations_DecayBudget

/-! Chapter 2, Fact 2.6 and Definition 2.7. The additive constant in
the polynomial bound covers every finite initial segment of a sequence. -/
namespace Foundations.SequenceBudgets
open DecayBudget Filter

def PolyBounded (f : ℕ → ℝ) :=
  ∃ c d : ℝ, 0<c ∧ 0<d ∧ ∀ n : ℕ, |f n| ≤ (n:ℝ)^c + d

theorem eventual_power (f : ℕ → ℝ) : PolyBounded f ↔
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, |f n| ≤ (n:ℝ)^c := by
  constructor
  · rintro ⟨c,d,hc,hd,h⟩
    obtain ⟨N,hN⟩ := exists_nat_gt (d+1)
    refine ⟨c+1,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn h1
    have hn' : (N:ℝ)≤n := by exact_mod_cast hn
    have h1' : (1:ℝ)≤n := by exact_mod_cast h1
    have hp := Real.one_le_rpow h1' hc.le
    rw [Real.rpow_add (by positivity : (0:ℝ)<n),Real.rpow_one]
    nlinarith [h n,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h1')]
  · rintro ⟨c,hc,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    let D := ∑ i ∈ Finset.range N, |f i|
    have hD : 0≤D := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    refine ⟨c,D+1,hc,by positivity,?_⟩
    intro n
    by_cases hn : N≤n
    · linarith [hN n hn]
    · have he : |f n|≤D := Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_range.mpr (by omega))
      linarith [Real.rpow_nonneg (Nat.cast_nonneg n) c]

theorem closure (e f Q R : ℕ → ℝ) (he : Small e) (hf : Small f)
    (hQ : PolyBounded Q) (hR : PolyBounded R) :
    Small (e+f) ∧ PolyBounded (Q+R) ∧ PolyBounded (Q*R) ∧ Small (Q*e) := by
  obtain ⟨c,hc,h⟩ := (eventual_power Q).1 hQ
  obtain ⟨d,hd,j⟩ := (eventual_power R).1 hR
  refine ⟨?_,(eventual_power _).2 ⟨max c d+1,by positivity,?_⟩,
    (eventual_power _).2 ⟨c+d,by positivity,?_⟩,?_⟩
  · intro t ht
    filter_upwards [precision e t 1 he ht,precision f t 1 hf ht] with n ha hb
    change |e n+f n| *(n:ℝ)^t < 1
    have bound := mul_le_mul_of_nonneg_right (abs_add_le (e n) (f n)) (Real.rpow_nonneg (Nat.cast_nonneg n) t)
    simp only [pow_one] at ha hb
    linarith [add_mul |e n| |f n| ((n:ℝ)^t)]
  · filter_upwards [h,j,eventually_ge_atTop 2] with n ha hb h2
    have hn : (2:ℝ) ≤ n := by exact_mod_cast h2
    have hp : 0<(n:ℝ) := by linarith
    have ha' := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤n) (le_max_left c d)
    have hb' := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤n) (le_max_right c d)
    rw [Real.rpow_add hp,Real.rpow_one]
    change |Q n+R n| ≤ _
    nlinarith [abs_add_le (Q n) (R n),mul_nonneg (Real.rpow_nonneg hp.le (max c d)) (sub_nonneg.mpr hn)]
  · filter_upwards [h,j,eventually_ge_atTop 1] with n ha hb hn
    change |Q n*R n| ≤ _
    rw [abs_mul,Real.rpow_add (by positivity : (0:ℝ)<n)]
    exact mul_le_mul ha hb (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro t ht
    filter_upwards [h,he (c+t) (by positivity),eventually_ge_atTop 1] with n ha hb hn
    change |Q n*e n| *(n:ℝ)^t < 1
    rw [abs_mul]
    rw [Real.rpow_add (by positivity : (0:ℝ)<n)] at hb
    calc
      _ ≤ ((n:ℝ)^c * |e n|)*(n:ℝ)^t := by gcongr
      _ = _ := by ring
      _ < 1 := hb

end Foundations.SequenceBudgets
