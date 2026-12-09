import Definitions.Def_Foundations_DistinctECBMachine

open Foundations SigabaNeo Cslib Foundations.DistinctECB Foundations.PRFOutputBlocks

theorem Foundations.DistinctECB.sampled_messages {ι : Type} (s : ℕ) (p : BlockCipher.Params)
    (E : Impl BlockCipher.sig) (hc : BlockCipher.Correct p E) (hs : BlockCipher.Secure p E)
    (μ : PMF ι) (t : ι → ℕ) (es : (i : ι) → Bool → Fin (t i) ↪ BitString p.blockLen)
    (A : ι → Machine) (C : ℕ) (hC : ∀ i b,
      Reduction.factor 0 (PRPSwitch.prfParams 0 p.keyLen p.blockLen) (t i) (es i b)*(A i).cost ≤ C) :
    let law := fun b => μ.bind fun i =>
      (((Cipher.cipherLaw (Runtime.params s p (t i)) (Runtime.impl s p (t i) E)
        (points (es i b)).flatten).map (frame p (t i))).bind (A i).run)
    |((law false) [true]).toReal - ((law true) [true]).toReal| ≤
      2*Real.sqrt ((C : ℝ)/2^p.secBits) := by
  sorry
