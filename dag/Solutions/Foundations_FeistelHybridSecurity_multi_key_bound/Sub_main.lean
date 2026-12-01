import Definitions.Def_Foundations_FeistelHybridSecurity

open Foundations SigabaNeo Cslib Crypto.LubyRackoff Foundations.FeistelThreeGame Foundations.FeistelThreeTape Foundations.FeistelNativeGame Foundations.FeistelHybridChallenger Foundations.FeistelHybridSecurity

theorem solution (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I) (A : Machine 1) :
    let p := bcParams u k n
    let B := impl u s k n I
    let D := machine n A
    D.cost≤factor n*A.cost ∧
    (Crypto.Game.advantage ((BlockCipher.bcExp p (BlockCipher.realPerm p B) A).map bit)
      ((BlockCipher.bcExp p (BlockCipher.idealPerm p) A).map bit) : ℝ) ≤
      (Crypto.Game.advantage (experiment u k n D (keyed s k n I))
        (experiment u k n D (Probability.PMF.uniformOfFintype (Tables n))) : ℝ) +
      (2*(A.time.choose 2 : ℝ)*(2^n : ℝ)⁻¹ + (A.time.choose 2 : ℝ)*((2^n : ℝ)⁻¹)^2) := by
  exact FeistelHybridSecurity.bound u s k n I hn hf A
