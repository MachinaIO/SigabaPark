import Definitions.Def_Foundations_RSA
import Mathlib.NumberTheory.DiophantineApproximation.Basic

theorem solution (p q e d k : ℕ)
    (hp : 2 ≤ p) (order : p ≤ q) (balance : q ≤ 2*p)
    (hd : 1 ≤ d) (small : (3*d)^4 < p*q)
    (canonical : e < (p-1)*(q-1)) (inverse : e*d = k*((p-1)*(q-1))+1) :
    ∃ i : ℕ, ((e:ℝ)/(p*q)).convergent i = (k:ℚ)/d ∧
      (((e:ℝ)/(p*q)).convergent i).den = d := by
  have approx : |(e : ℚ)/(p*q) - (k : ℚ)/d| < 1/(2*(d : ℚ)^2) := by
    have hq : 1 ≤ q := by omega
    have hφ : 0 < (p-1)*(q-1) := Nat.mul_pos (by omega) (by omega)
    have hk : k ≤ d := by
      by_contra! h
      have h₁ := Nat.mul_le_mul_right ((p-1)*(q-1)) h.le
      have h₂ := Nat.mul_le_mul_right d canonical.le
      nlinarith
    have hbound : 6*d^2 < p := by
      by_contra! h
      have hh := Nat.mul_le_mul h h
      nlinarith [Nat.mul_le_mul_left p balance]
    have hmargin : 2*d^2*(p+q) < p*q := by
      calc
        _ ≤ 2*d^2*(3*p) := Nat.mul_le_mul_left _ (by omega)
        _ = (6*d^2)*p := by ring
        _ < p*p := Nat.mul_lt_mul_of_pos_right hbound (by omega)
        _ ≤ p*q := Nat.mul_le_mul_left _ order
    have hm : 2*(d:ℚ)^2*(p+q) < p*q := by exact_mod_cast hmargin
    have hprod : (e:ℚ)*d = k*((p:ℚ)-1)*((q:ℚ)-1)+1 := by
      have h := congrArg (fun a : ℕ => (a:ℚ)) inverse
      simpa [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub hq, mul_assoc] using h
    have dp : (0:ℚ)<d := by exact_mod_cast (show 0<d by omega)
    have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    have qp : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
    have gap : (e:ℚ)*d-k*(p*q) = 1-k*(p+q-1) := by linarith only [hprod]
    have ge : (0:ℚ) ≤ k*(p+q-1) := mul_nonneg (by positivity) (by linarith [show (2:ℚ) ≤ p by exact_mod_cast hp])
    have le : (k:ℚ)*(p+q-1) ≤ d*(p+q) :=
      mul_le_mul (by exact_mod_cast hk) (by linarith) (by linarith [show (2:ℚ) ≤ p by exact_mod_cast hp]) (by positivity)
    have lo := mul_le_mul_of_nonneg_left le (show 0 ≤ 2*(d:ℚ) by positivity)
    have hi : 2*(d:ℚ) < p*q := by
      have h : 1 ≤ (d:ℚ)*(p+q) := by
        apply one_le_mul_of_one_le_of_one_le
        · exact_mod_cast hd
        · linarith [show (2:ℚ) ≤ p by exact_mod_cast hp]
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(d:ℚ) by positivity)]
    rw [abs_lt]
    constructor <;> field_simp <;> nlinarith [congrArg (fun x : ℚ => 2*d*x) gap,
      mul_nonneg (show 0 ≤ 2*(d:ℚ) by positivity) ge]
  have cop : Nat.Coprime d k := by
    apply Nat.coprime_of_dvd
    intro l hl hld hlk
    have A : l ∣ e*d := hld.trans (dvd_mul_left d e)
    have B : l ∣ k*((p-1)*(q-1)) := hlk.trans (dvd_mul_right _ _)
    rw [inverse] at A
    exact hl.not_dvd_one ((Nat.dvd_add_iff_right B).mpr A)
  have den : ((k:ℚ)/d).den = d := by
    rw [Rat.natCast_div_eq_divInt, Rat.den_divInt]
    simp [show d ≠ 0 by omega, cop.gcd_eq_one]
  have hreal : |(e:ℝ)/(p*q) - ((k:ℚ)/d : ℚ)| < 1/(2*((((k:ℚ)/d).den:ℝ))^2) := by
    rw [den]
    simpa using (Rat.cast_lt (K := ℝ)).2 approx
  obtain ⟨i, hi⟩ := Real.exists_rat_eq_convergent hreal
  exact ⟨i, hi.symm, hi ▸ den⟩
