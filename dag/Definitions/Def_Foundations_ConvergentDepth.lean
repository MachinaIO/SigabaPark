import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Nat.Size

/-! For a nonnegative rational with denominator of bit length b, all
continued-fraction convergents occur among the first 2b+1 indices. -/
namespace Foundations.ConvergentDepth
private theorem step (a b i : ℕ) : ((a:ℝ)/b).convergent (i+1) =
    ⌊(a:ℝ)/b⌋ + (((b:ℝ)/((a%b:ℕ):ℝ)).convergent i)⁻¹ := by
  rw [Real.convergent_succ,Int.fract_div_natCast_eq_div_natCast_mod,inv_div]

theorem stable (bits a b k : ℕ) (cap : b<2^bits) :
    ((a:ℝ)/b).convergent (2*bits+k)=((a:ℝ)/b).convergent (2*bits) := by
  induction bits generalizing a b with
  | zero =>
    have hb : b=0 := by simpa using cap
    simp [hb,Real.convergent_of_zero]
  | succ bits ih =>
    by_cases hb : b=0
    · simp [hb,Real.convergent_of_zero]
    by_cases hr : a%b=0
    · rw [show 2*(bits+1)+k=(2*bits+1+k)+1 by omega,show 2*(bits+1)=(2*bits+1)+1 by omega,
        step,step,hr]
      simp [Real.convergent_of_zero]
    have hlt := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have h₂ : b%(a%b)<2^bits := by
      rw [pow_succ] at cap
      by_cases h : a%b≤b/2
      · have := Nat.mod_lt b (Nat.pos_of_ne_zero hr);omega
      · rw [Nat.mod_eq_sub_mod hlt.le,Nat.mod_eq_of_lt (by omega)]
        omega
    rw [show 2*(bits+1)+k=(2*bits+k+1)+1 by omega,show 2*(bits+1)=(2*bits+1)+1 by omega,
      step,step (b) (a%b),step,step (b) (a%b),ih _ _ h₂]

theorem all (a b i : ℕ) : ∃ j≤2*Nat.size b,
    ((a:ℝ)/b).convergent i=((a:ℝ)/b).convergent j := by
  by_cases h : i≤2*Nat.size b
  · exact ⟨i,h,rfl⟩
  · refine ⟨_,le_rfl,?_⟩
    have s := stable (Nat.size b) a b (i-2*Nat.size b) (Nat.lt_size_self _)
    rwa [show 2*Nat.size b+(i-2*Nat.size b)=i by omega] at s

end Foundations.ConvergentDepth
