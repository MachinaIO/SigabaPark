import Definitions.Def_Foundations_PrimeShamirTapePrivacy

/-! Precision of the bounded fair-bit prime-field sharing algorithms. Choosing
the block width before choosing any key, adversary or coalition achieves the
requested all-event security level. -/
namespace Foundations.PrimeShamirTapePrecision
open scoped ENNReal NNReal

def bits (q k s : ℕ) := q.size+k.size+s

theorem error (q k s : ℕ) :
    (k:ℝ≥0∞)*((q:ℝ≥0∞)/2^bits q k s) ≤ 1/(2:ℝ≥0∞)^s := by
  have hq : (q:ℝ≥0∞) ≤ 2^q.size := by exact_mod_cast (Nat.lt_size_self q).le
  have hk : (k:ℝ≥0∞) ≤ 2^k.size := by exact_mod_cast (Nat.lt_size_self k).le
  rw [← mul_div_assoc]
  calc
    _ ≤ ((2:ℝ≥0∞)^k.size * 2^q.size) / 2^bits q k s := by gcongr
    _ = _ := by
      rw [bits,pow_add,pow_add,mul_comm ((2:ℝ≥0∞)^k.size)]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      simp only [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
      field_simp

end Foundations.PrimeShamirTapePrecision
