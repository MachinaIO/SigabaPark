import Definitions.Def_Foundations_PRFOutputBlocksSingle

open Foundations SigabaNeo Foundations.PRFOutputBlocks

theorem Foundations.PRFOutputBlocks.secure_single_block (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (e : Fin 1 ↪ (Fin p.inLen → Bool)) (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (hbits : 2^s * Single.factor s p ≤ 2^p.secBits) :
    PRG.Secure (params s p 1) (Generator.impl s p I 1 e) := by
  sorry
