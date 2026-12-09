import Definitions.Def_Foundations_DistinctECBSecurity

open Foundations SigabaNeo Cslib Foundations.DistinctECB.Game Foundations.DistinctECBChallenger

theorem solution (s : ℕ) (p : BlockCipher.Params) (I : Impl BlockCipher.sig) (L : ℕ)
    (hn : 0<p.blockLen) (hc : BlockCipher.Correct p I) (hs : BlockCipher.Secure p I)
    (level : ∀ b,4*2^s*factor s p L b≤2^p.secBits) (A : Machine 1) :
    IndistBits s A.cost (outputsOne (realExp s p I L false A)) (outputsOne (realExp s p I L true A)) := by
  exact DistinctECBSecurity.secure s p I L hn hc hs level A
