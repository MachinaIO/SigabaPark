import Definitions.Def_Foundations_SAEPTwoBlocks
import CslibFrontier.Crypto.Negligible.Basic

/-! # The RSA short-solution loss under the stated fractional-width margin
The decoder allows the complete range of canonical preimages. Truncating
the RSA representative by one leading bit changes the exceptional-set
estimate by a constant factor, uniformly over generated moduli. -/
namespace Foundations.SAEPMargin
open SigabaNeo Cslib SAEPTwoBlocks

theorem interval (N b : ℕ) (fits : b+1≤N.size) :
    bound N (N.size-1-b)≤2^(b+1) := by
  unfold bound
  apply Nat.succ_le_of_lt
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  rw [←pow_add,show b+1+(N.size-1-b)=N.size by omega]
  exact (Nat.sub_le _ _).trans_lt (Nat.lt_size_self N)

theorem count (N b L : ℕ) (pos : 0<N) (hL : 0<L) (fits : b+1≤N.size)
    (margin : (2*L+1)*b≤L*N.size) :
    (2*bound N (N.size-1-b)-1)^2*2^(b/L)≤32*N := by
  have base := interval N b fits
  have head : 2*bound N (N.size-1-b)-1≤2^(b+2) := by rw [pow_succ];omega
  have div := Nat.div_mul_le_self b L
  have exp : 2*b+b/L≤N.size := by
    apply Nat.le_of_mul_le_mul_left (c:=L) _ hL
    rw [Nat.mul_add]
    nlinarith
  have lower : 2^(N.size-1)≤N := Nat.lt_size.mp (by have := Nat.size_pos.mpr pos;omega)
  calc
    _ ≤ (2^(b+2))^2*2^(b/L) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left head _)
    _ = 2^((b+2)*2+b/L) := by rw [pow_add _ ((b+2)*2) (b/L),pow_mul]
    _ ≤ 2^(5+(N.size-1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 32*N := by rw [pow_add];exact Nat.mul_le_mul_left _ lower

theorem probability {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (b L : ℕ) (hL : 0<L) (fits : b+1≤(p*q).size) (margin : (2*L+1)*b≤L*(p*q).size)
    (bp : bound (p*q) ((p*q).size-1-b)≤p) (bq : bound (p*q) ((p*q).size-1-b)≤q)
    (unit : IsUnit ((2:ZMod (p*q))^((p*q).size-1-b))) (x : ℕ) (hx : x<p*q) :
    ((Probability.PMF.uniformOfFintype (ZMod (p*q))).toOuterMeasure
      (failure (p*q) ((p*q).size-1-b) x)).toReal ≤ 32/(2:ℝ)^(b/L) := by
  apply (failure_probability hp hq _ bp bq unit x hx).trans
  have hn := Nat.mul_pos hp.pos hq.pos
  apply (div_le_div_iff₀ (by exact_mod_cast hn) (by positivity)).mpr
  exact_mod_cast count (p*q) b L hn hL fits margin

open scoped NNReal

theorem divided_width (b t : ℕ → ℕ) (L : ℕ) (hl : 0<L) (wide : ∀ n,t n≤b n)
    (tag : Crypto.Negligible (fun n => ((2:ℝ≥0)^(t n))⁻¹)) :
    Crypto.Negligible (fun n => 32*((2:ℝ≥0)^(b n/L))⁻¹) := by
  suffices h : Crypto.Negligible (fun n => ((2:ℝ≥0)^(b n/L))⁻¹) from h.const_mul (32:ℝ≥0)
  rw [Crypto.negligible_iff]
  intro d δ pos
  have small := (Crypto.negligible_iff _).mp tag (d*L) (δ^L/(2:ℝ≥0)^L) (by positivity)
  obtain ⟨M,hM⟩ := small
  refine ⟨M,fun n hn => ?_⟩
  have exp : t n≤(b n/L)*L+L := by
    have rem := Nat.mod_lt (b n) hl
    have eq := Nat.mod_add_div (b n) L
    have sz := wide n
    rw [Nat.mul_comm L] at eq
    omega
  have slack : (((2:ℝ≥0)^(b n/L))⁻¹)^L ≤ (2:ℝ≥0)^L*((2:ℝ≥0)^(t n))⁻¹ := by
    rw [inv_pow]
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [inv_mul_eq_div,div_le_iff₀ (by positivity),←pow_mul,←pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  apply (pow_lt_pow_iff_left₀ (by positivity) pos.le hl.ne').mp
  rw [mul_pow,←pow_mul]
  calc (n:ℝ≥0)^(d*L)*_ ≤ (n:ℝ≥0)^(d*L)*((2:ℝ≥0)^L*((2:ℝ≥0)^(t n))⁻¹) :=
        mul_le_mul_right slack _
       _ = ((n:ℝ≥0)^(d*L)*((2:ℝ≥0)^(t n))⁻¹)*(2:ℝ≥0)^L := by ring
       _ < _ := (lt_div_iff₀ (by positivity)).mp (hM n hn)

end Foundations.SAEPMargin
