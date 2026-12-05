import Definitions.Def_Foundations_TripleIdealCipherChainCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-! Occupancy cutoff for the three-chain event in Theorem 4.13. -/
namespace Foundations.TripleIdealCipher
open PermutationDomains

private theorem occupancy (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    let d := ⌈8*((k : ℝ)/n + Real.log n)⌉₊
    (n : ℝ)^2 * k.choose d / (n : ℝ)^d ≤ 1/(k : ℝ) := by
  let d := ⌈8*((k : ℝ)/n + Real.log n)⌉₊
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hv := Real.pow_div_factorial_le_exp (x := 2*(k : ℝ)/n) (by positivity) d
  have hc := Nat.choose_le_pow_div (α := ℝ) d k
  have hlog : Real.log k ≤ Real.log n + (k : ℝ)/n := by
    have := Real.log_le_sub_one_of_pos (div_pos hk' hn')
    rw [Real.log_div hk'.ne' hn'.ne'] at this
    linarith
  have hfloor : 8*((k : ℝ)/n + Real.log n) ≤ d := Nat.le_ceil _
  have hw : 2*Real.log n + Real.log k + 2*(k : ℝ)/n ≤ (d : ℝ)*Real.log 2 := by
    have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmul := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg d)
    rw [mul_div_assoc] 
    linarith [div_pos hk' hn']
  have he := Real.exp_le_exp.mpr hw
  rw [Real.exp_add,Real.exp_add,show 2*Real.log n = Real.log n + Real.log n by ring,
    Real.exp_add,Real.exp_log hn',Real.exp_log hk',Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  change (n : ℝ)^2 * k.choose d / (n : ℝ)^d ≤ 1/(k : ℝ)
  apply (div_le_div_iff₀ (pow_pos hn' d) hk').mpr
  have ht : (2*(k : ℝ)/n)^d/(d.factorial : ℝ) * ((n : ℝ)^2*k) ≤ (2:ℝ)^d := by
    calc
      _ ≤ Real.exp (2*(k : ℝ)/n) * ((n : ℝ)^2*k) := by gcongr
      _ ≤ _ := by simpa only [sq, mul_comm (Real.exp _) _] using he
  rw [div_pow,mul_pow] at ht
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hk'.le)
  field_simp at ht ⊢
  convert ht using 1 <;> ring

/-- A concrete occupancy estimate with the scale of the quadratic term in Theorem 4.13. -/
theorem sharp {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Nonempty X] (ask : Ask K X) (q : ℕ) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    chainProbability ask q ≤ 17 * max (k/n) (Real.logb 2 n) * (q : ℝ)^2/k^3 + 1/k := by
  let k : ℝ := Fintype.card K
  let n : ℝ := Fintype.card X
  have hk : 0 < k := by dsimp [k]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := X)
  have hl := Real.log_nonneg hn1
  let M := max (k/n) (Real.logb 2 n)
  have hM : 1 ≤ M := by
    by_cases h : Fintype.card X = 1
    · apply le_trans _ (le_max_left ..)
      simp only [n,h,Nat.cast_one,div_one]
      dsimp [k]; exact_mod_cast Fintype.card_pos (α := K)
    · apply le_trans _ (le_max_right ..)
      apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hn).mpr
      rw [Real.rpow_one]
      have := Fintype.card_pos (α := X)
      dsimp [n]; exact_mod_cast (show 2 ≤ Fintype.card X by omega)
  have hlog : Real.log n ≤ M := by
    apply le_trans _ (le_max_right ..)
    rw [Real.logb,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    simpa using mul_le_mul_of_nonneg_left h2 hl
  let d := ⌈8*(k/n + Real.log n)⌉₊
  have hd : (d:ℝ) ≤ 17*M := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 8*(k/n + Real.log n) by positivity)
    change (⌈8*(k/n + Real.log n)⌉₊:ℝ) ≤ _
    linarith [show k/n ≤ M from le_max_left ..]
  have ho := occupancy (Fintype.card K) (Fintype.card X) Fintype.card_pos Fintype.card_pos
  apply (bound ask q d).trans
  apply add_le_add _ ho
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (q:ℝ)^2*d ≤ 17*M*(q:ℝ)^2
  rw [mul_comm (17*M)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end Foundations.TripleIdealCipher
