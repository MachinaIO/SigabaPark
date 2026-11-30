import Definitions.Def_Foundations_Impl_RSAHashCoinTape

open Cslib Foundations Foundations.RSAHashBridge

theorem solution (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) :
    (BitString.uniformList (totalCoins rp T)).map (publicFrom rp T fb) = publicSampler rp T fb := by
  exact coin_law rp T fb
