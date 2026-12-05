import Definitions.Def_Foundations_IBEBirthdayGrowth
/-! # Qualitative selective-to-adaptive security accounting
A polynomial multiplicative loss on a negligible selective advantage plus
the explicit birthday term is negligible. -/
namespace Foundations.IBESelectiveGrowth
open IBEBirthdayGrowth
def Negligible (f : ℕ → ℚ) := ∀ c : ℕ, ∃ T, ∀ l≥T, |f l|<1/(l:ℚ)^c
theorem transfer (adaptive selective : ℕ → ℚ) (q N : ℕ → ℕ)
    (poly : PolyBound q) (large : SuperPoly N) (small : Negligible selective)
    (loss : ∀ l, |adaptive l| ≤ q l*|selective l| + ((q l).choose 2 : ℚ)/(N l : ℚ)) :
    Negligible adaptive := by
  obtain ⟨d,Tq,hq⟩ := poly
  intro c
  obtain ⟨Ts,hs⟩ := small (d+(c+1))
  obtain ⟨Tb,hb⟩ := negligible q N ⟨d,Tq,hq⟩ large (c+1)
  refine ⟨max 2 (max Tq (max Ts Tb)),fun l hl => ?_⟩
  have hl2 : 2≤l := by omega
  have pos : 0<(l:ℚ) := by exact_mod_cast (show 0<l from by omega)
  have cap : (q l : ℚ) ≤ (l:ℚ)^d := by exact_mod_cast hq l (by omega)
  have H := hs l (by omega)
  have B := hb l (by omega)
  have first : (q l : ℚ)*|selective l| < 1/(l:ℚ)^(c+1) := by
    refine (mul_le_mul_of_nonneg_right cap (abs_nonneg _)).trans_lt ?_
    rw [pow_add] at H
    have H' := mul_lt_mul_of_pos_left H (pow_pos pos d)
    convert H' using 1
    field_simp
  have absorb : (1/(l:ℚ)^(c+1))+(1/(l:ℚ)^(c+1)) ≤ 1/(l:ℚ)^c := by
    have two : (2:ℚ)≤l := by exact_mod_cast hl2
    rw [pow_succ]
    field_simp
    nlinarith [pow_pos pos c]
  exact (loss l).trans_lt ((add_lt_add first B).trans_le absorb)
end Foundations.IBESelectiveGrowth
