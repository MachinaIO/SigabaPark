import Definitions.Def_Foundations_FeistelNativeGame

open Foundations SigabaNeo Cslib Crypto.LubyRackoff Foundations.FeistelThreeGame Foundations.FeistelThreeTape

theorem Foundations.FeistelNativeGame.native_bound (u s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n) I) (A : Machine 1) :
    let F := round s k n I
    let D := observer u k n A
    |outputsOne (BlockCipher.bcExp (bcParams u k n) (BlockCipher.realPerm (bcParams u k n) (impl u s k n I)) A) -
      outputsOne (BlockCipher.bcExp (bcParams u k n) (BlockCipher.idealPerm (bcParams u k n)) A)| ≤
      ∑ j ∈ Finset.range 3, (Crypto.PRF.advantage F (feistel3Reduction F j D) : ℝ) +
      (2*(A.time.choose 2 : ℝ)*(2^n : ℝ)⁻¹ + (A.time.choose 2 : ℝ)*((2^n : ℝ)⁻¹)^2) := by
  sorry
