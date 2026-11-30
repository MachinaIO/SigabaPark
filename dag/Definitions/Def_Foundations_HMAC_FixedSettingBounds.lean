import Definitions.Def_Foundations_HMAC_RedUniform

/-! # Specializing HMAC costs to a fixed setting
The fixed lengths and target security level may enter the leading coefficient.
The forwarding reduction fixes the adversary input and has linear cost in the
adversary independently of the source NMAC security parameter.
-/
namespace Foundations.HMAC.FixedSettingBounds

theorem absorb (C d e J b z : ℕ) (hz : 1≤z) :
    C*((b+d+1)*z)^e ≤ (C*(d+1)^e+J)*((b+1)*z)^(e+1) := by
  have h : b+d+1≤(d+1)*(b+1) := by nlinarith [Nat.zero_le (d*b)]
  have hx : 1≤(b+1)*z := Nat.mul_pos (by omega) hz
  calc
    _ ≤ C*(((d+1)*(b+1))*z)^e := by gcongr
    _ = (C*(d+1)^e)*((b+1)*z)^e := by rw [Nat.mul_assoc,mul_pow,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right hx (by omega))

theorem forward (C d e J z : ℕ) (hz : 1≤z) : J*z≤(C*(d+1)^e+J)*z^(e+1) := by
  apply Nat.mul_le_mul (Nat.le_add_left ..)
  simpa using (Nat.pow_le_pow_right hz (show 1≤e+1 by omega))

end Foundations.HMAC.FixedSettingBounds
