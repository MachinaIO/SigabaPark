import Definitions.Def_Foundations_HORSTFrontier
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The HORST shared-path size bound at every positive subset size

Boneh–Shoup §14.4.1, p. 594. At a dyadic cut the packed proof has at most
the number of roots of that cut plus a linear contribution below the cut.
Convexity of x log x gives the stated k log₂(2^d/k) bound between dyadic
subset sizes. The root and the k secret preimages are additional words. -/
namespace Foundations.HORSTFrontier
open HORST

private theorem chord (x : ℝ) (h₁ : 1≤x) (h₂ : x≤2) :
    x*Real.logb 2 x ≤ 2*(x-1) := by
  have hh := Real.convexOn_mul_log.2 (show (1:ℝ)∈Set.Ici 0 by norm_num)
    (show (2:ℝ)∈Set.Ici 0 by norm_num) (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁) (by ring)
  rw [smul_eq_mul,smul_eq_mul,show (2-x)*1+(x-1)*2=x by ring] at hh
  simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add] at hh
  rw [Real.logb,←mul_div_assoc,div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith

theorem logarithmic {Y : Type} (d : ℕ) (P : Finset (Index d)) (hn : P.Nonempty)
    (a : Proof Y d (selection P)) :
    ((pack d (selection P) a).length:ℝ) ≤ P.card*Real.logb 2 ((2:ℝ)^d/P.card) := by
  let k := P.card
  let r := Nat.log 2 k
  have hk : 0<k := hn.card_pos
  have hlow : 2^r≤k := Nat.pow_log_le_self _ hk.ne'
  have hup : k<2^(r+1) := Nat.lt_pow_succ_log_self (by decide) k
  have htot : k≤2^d := by simpa [k,Index] using Finset.card_le_univ P
  have hr : r≤d := by
    by_contra! hh
    have hh' := Nat.pow_lt_pow_right (by decide : 1<2) hh
    omega
  rw [packed]
  change (words d (selection P):ℝ) ≤ k*Real.logb 2 ((2:ℝ)^d/k)
  have hK : (0:ℝ)<k := by exact_mod_cast hk
  have hpow : (0:ℝ)<2^r := by positivity
  by_cases he : k=2^r
  · have H := size d r (selection P) hr (by rw [hits_card]; exact he)
    rw [hits_card] at H
    have H' : (words d (selection P):ℝ) ≤ (d-r:ℕ)* (k:ℝ) := by exact_mod_cast H
    apply H'.trans_eq
    rw [Nat.cast_sub hr,Real.logb_div (by positivity) hK.ne',Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    rw [he,Nat.cast_pow]; norm_num [Real.logb_pow]; ring
  · have hr' : r+1≤d := by
      by_contra! h
      have eq : r=d := by omega
      exact he (Nat.le_antisymm (eq ▸ htot) hlow)
    have H := layers d (r+1) (selection P) hr'
    rw [hits_card] at H
    change words d (selection P)+k ≤ 2^(r+1)+(d-(r+1))*k at H
    have h' : (words d (selection P):ℝ)+k ≤ (2:ℝ)^(r+1)+(d-(r+1):ℕ)*(k:ℝ) := by exact_mod_cast H
    rw [Nat.cast_sub hr',Nat.cast_succ,pow_succ] at h'
    have lo : (2:ℝ)^r≤k := by exact_mod_cast hlow
    have up : (k:ℝ)≤2^r*2 := by exact_mod_cast (hup.le.trans_eq (pow_succ ..))
    have hx := chord ((k:ℝ)/2^r) ((le_div_iff₀ hpow).mpr (by simpa))
      ((div_le_iff₀ hpow).mpr (by linarith))
    rw [Real.logb_div hK.ne' hpow.ne',Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hx
    have hy := mul_le_mul_of_nonneg_right hx hpow.le
    field_simp at hy
    rw [Real.logb_div (by positivity) hK.ne',Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
    nlinarith

end Foundations.HORSTFrontier
