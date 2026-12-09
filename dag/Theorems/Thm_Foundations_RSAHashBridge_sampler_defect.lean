import Definitions.Def_Foundations_Impl_RSAHashPublicSampler

open Foundations Foundations.RSA Foundations.RSATDF Foundations.NumberKit Foundations.RSAHashBridge

theorem Foundations.RSAHashBridge.sampler_defect (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty)
    (hℓ : 1 ≤ rp.primeBits) (T : ℕ) (fb : ℕ × ℕ) :
    Dominated (publicSampler rp T fb) (publicIdeal rp h) 1
      (primeRate rp ^ T + primeRate rp ^ T + (15/16 : ℝ)^T) := by
  sorry
