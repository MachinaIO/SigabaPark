import Definitions.Def_Foundations_DistinctECBMachine
import Definitions.Def_Foundations_DistinctECB

namespace Foundations.DistinctECB
open Cslib SigabaNeo PRFOutputBlocks

private theorem squared {x y : ℝ} (h : |x| ≤ 2*|y|) : x^2 ≤ 4*y^2 := by
  have e := mul_self_le_mul_self (abs_nonneg _) h
  nlinarith [sq_abs x,sq_abs y]

theorem fixed_bits (s : ℕ) (p : BlockCipher.Params) (E : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct p E) (hs : BlockCipher.Secure p E)
    (t : ℕ) (es : Bool → Fin t ↪ BitString p.blockLen) (A : Machine)
    (hbits : ∀ b, 4*2^s*Reduction.factor 0 (PRPSwitch.prfParams 0 p.keyLen p.blockLen) t (es b) ≤ 2^p.secBits) :
    let real := fun b => A.acceptProb ((ciphertext p t (es b) (BlockCipher.realPerm p E)).map (frame p t))
    IndistBits s A.cost (real false) (real true) := by
  let real := fun b => A.acceptProb ((ciphertext p t (es b) (BlockCipher.realPerm p E)).map (frame p t))
  obtain ⟨b,h₁,h₂⟩ := fixed_pair p E hc t es A
  let D := wrapper p t (es b) A
  let f := Reduction.factor 0 (PRPSwitch.prfParams 0 p.keyLen p.blockLen) t (es b)
  let Δ := outputsOne (BlockCipher.bcExp p (BlockCipher.realPerm p E) D) -
    outputsOne (BlockCipher.bcExp p (BlockCipher.idealPerm p) D)
  change |real false-real true| ≤ 2*|Δ| at h₁
  have hsq : (real false-real true)^2 ≤ 4*Δ^2 := squared h₁
  have hb : 4*(2:ℝ)^s*(f:ℝ) ≤ 2^p.secBits := by exact_mod_cast hbits b
  have hf : (0:ℝ) < f := by exact_mod_cast (show 0 < f by exact Nat.add_pos_left Nat.zero_lt_one _)
  have hred : (D.cost : ℝ) ≤ (f:ℝ)*A.cost := by exact_mod_cast h₂
  have hsec : (2:ℝ)^p.secBits*Δ^2 ≤ D.cost := hs D
  change (2:ℝ)^s*(real false-real true)^2 ≤ A.cost
  apply le_of_mul_le_mul_left _ hf
  calc
    _ ≤ (f:ℝ)*((2:ℝ)^s*(4*Δ^2)) := by gcongr
    _ = (4*(2:ℝ)^s*f)*Δ^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans (hsec.trans hred)

end Foundations.DistinctECB
