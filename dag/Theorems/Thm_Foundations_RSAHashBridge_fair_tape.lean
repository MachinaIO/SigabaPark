import Definitions.Def_Foundations_Impl_RSAHashCoinTape

open Cslib Foundations Foundations.RSAHashBridge

theorem Foundations.RSAHashBridge.fair_tape (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) :
    (BitString.uniformList (totalCoins rp T)).map (publicFrom rp T fb) = publicSampler rp T fb := by
  sorry
