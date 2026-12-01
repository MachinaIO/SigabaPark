import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
/-! # Asymptotic size of the adaptive ROM collision term
A polynomial query bound and a super-polynomial identity space make the
birthday correction negligible at every inverse-polynomial scale. -/
namespace Foundations.IBEBirthdayGrowth
def PolyBound (q : ℕ → ℕ) := ∃ d T, ∀ l≥T,q l≤l^d
def SuperPoly (N : ℕ → ℕ) := ∀ d, ∃ T, ∀ l≥T,l^d<N l
theorem negligible (q N : ℕ → ℕ) (hq : PolyBound q) (hN : SuperPoly N) :
    ∀ c, ∃ T, ∀ l≥T, ((q l).choose 2 : ℚ)/(N l : ℚ) < 1/(l:ℚ)^c := by
  obtain ⟨d,Tq,hq⟩ := hq
  intro c
  obtain ⟨Tn,hn⟩ := hN (d*2+c)
  refine ⟨max 1 (max Tq Tn),fun l hl => ?_⟩
  have hl' : 0<l := by omega
  have h := hn l (by omega)
  have hn' : 0<N l := by omega
  have hq' := hq l (by omega)
  have bound : (q l).choose 2*l^c < N l := by
    calc
      _ ≤ (q l)^2*l^c := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
      _ ≤ (l^d)^2*l^c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq' _)
      _ = l^(d*2+c) := by rw [pow_add,pow_mul]
      _ < _ := h
  apply (div_lt_div_iff₀ (by exact_mod_cast hn') (pow_pos (by exact_mod_cast hl') c)).mpr
  rw [one_mul]
  exact_mod_cast bound
end Foundations.IBEBirthdayGrowth
