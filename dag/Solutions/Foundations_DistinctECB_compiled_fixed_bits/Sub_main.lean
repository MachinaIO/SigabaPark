import Definitions.Def_Foundations_DistinctECBBits

open Foundations Foundations.DistinctECB SigabaNeo Cslib

theorem solution (s : ℕ) (p : BlockCipher.Params) (E : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct p E) (hs : BlockCipher.Secure p E)
    (t : ℕ) (es : Bool → Fin t ↪ BitString p.blockLen) (A : Machine)
    (hbits : ∀ b, 4*2^s*PRFOutputBlocks.Reduction.factor 0 (PRPSwitch.prfParams 0 p.keyLen p.blockLen) t (es b) ≤ 2^p.secBits) :
    let accept := fun b => A.acceptProb ((Cipher.cipherLaw (Runtime.params s p t) (Runtime.impl s p t E)
      (PRFOutputBlocks.points (es b)).flatten).map (frame p t))
    IndistBits s A.cost (accept false) (accept true) := by
  simpa only [Runtime.cipher_law] using fixed_bits s p E hc hs t es A hbits
