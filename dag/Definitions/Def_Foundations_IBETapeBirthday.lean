import Definitions.Def_Foundations_IBEIdentityCollisions
/-! # Birthday bound on the presampled digest tape
The tape is sampled independently before the master public key. This finite
count bounds the exact exceptional mass in the selective replay. -/
namespace Foundations.IBETapeBirthday
open IBEIdentityCollisions
theorem counting (n t : ℕ) :
    n*n^t ≤ n*n.descFactorial t+t.choose 2*n^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : n*n.descFactorial t ≤ (n-t)*n.descFactorial t + t*n^t := by
      calc
        _ ≤ ((n-t)+t)*n.descFactorial t := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by rw [Nat.add_mul];gcongr;exact Nat.descFactorial_le_pow _ _
    have h2 := Nat.mul_le_mul_left n ih
    have h3 := Nat.mul_le_mul_left n h1
    rw [Nat.descFactorial_succ,Nat.choose_succ_succ,Nat.choose_one_right,pow_succ]
    nlinarith
theorem bound (n t : ℕ) (hn : 0<n) : probability t n ≤ (t.choose 2 : ℚ)/n := by
  unfold probability
  rw [count_eq]
  apply (div_le_div_iff₀ (pow_pos (by exact_mod_cast hn) _) (by exact_mod_cast hn)).mpr
  rw [Nat.cast_sub (Nat.descFactorial_le_pow _ _)]
  have h : (n:ℚ)*n^t ≤ n*(n.descFactorial t)+(t.choose 2)*n^t := by exact_mod_cast counting n t
  push_cast
  nlinarith
end Foundations.IBETapeBirthday
