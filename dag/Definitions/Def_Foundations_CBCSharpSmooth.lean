/-
Portions adapted from CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC.
Copyright (c) 2026 Karn Seth. Released under the Apache 2.0 license.
-/
import Definitions.Def_Foundations_CBCOrderedCount
import Batteries.Tactic.OpenPrivate

/-! # Prefix-free CBC smoothness with the half-square collision term -/
namespace Foundations.CBCSharpSmooth
open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal
open private cbcGoodFunction cbcNodeSet card_cbcGoodFunction_le card_cbcNodeSet_le from CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC
variable {n : ℕ}

theorem smooth (n q ℓ : ℕ) :
    CBCSmooth n q ℓ ((q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n)) := by
  classical
  rw [cbcSmooth_iff]
  intro inputs hinj hpf tags
  set N := Fintype.card (BitString n → BitString n)
  set K := (Finset.univ.filter (fun g : BitString n → BitString n =>
    ∀ i, cbcMacFinite g (inputs i) = tags i)).card
  set G := (Finset.univ.filter (fun g : BitString n → BitString n =>
    cbcGoodFunction inputs g)).card
  set B := (Finset.univ.filter (fun g : BitString n → BitString n =>
    ¬ cbcGoodFunction inputs g)).card
  set M := (cbcNodeSet inputs).card
  have hGB : G + B = N := Finset.card_filter_add_card_filter_not _
  have hB : B * 2 ^ n * 2 ≤ M ^ 2 * N := CBCOrderedCount.count inputs
  have hG : G ≤ K * (2 ^ n) ^ q := card_cbcGoodFunction_le inputs hinj hpf tags
  have hM : M ≤ q * ℓ := card_cbcNodeSet_le inputs
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hX : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hY : (0 : ℝ) < ((2 : ℝ) ^ n) ^ q := by positivity
  have hpow : (2 : ℝ) ^ (-((n * q : ℕ) : ℤ)) = 1 / ((2 : ℝ) ^ n) ^ q := by
    rw [zpow_neg, zpow_natCast, pow_mul, one_div]
  rw [hpow, le_div_iff₀ hNpos]
  have hGBr : (G : ℝ) + B = N := by exact_mod_cast hGB
  have hBr : (B : ℝ) * (2 * (2 : ℝ) ^ n) ≤ (M : ℝ) ^ 2 * N := by rw [mul_comm (2:ℝ) ((2:ℝ)^n),←mul_assoc];exact_mod_cast hB
  have hGr : (G : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ q := by exact_mod_cast hG
  have hMr : (M : ℝ) ≤ q * ℓ := by exact_mod_cast hM
  have hM2 : (M : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hMr 2
  have hBd : (B : ℝ) ≤ (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*(2:ℝ)^n)]
    exact hBr.trans (mul_le_mul_of_nonneg_right hM2 (le_of_lt hNpos))
  rw [show (1 - (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n)) * (1 / ((2 : ℝ) ^ n) ^ q) * N =
      ((1 - (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n)) * N) / ((2 : ℝ) ^ n) ^ q by ring,
    div_le_iff₀ hY]
  nlinarith

end Foundations.CBCSharpSmooth
