import Definitions.Def_Foundations_CBC_Impl

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen maxBlocks : ℕ) :
    ∃ K d : ℕ, ∀ bc : Impl BlockCipher.sig,
      BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
      ∃ impl : Impl Cipher.sig,
        CBC.IsCBCImpl (CBC.params secBits keyLen blockLen maxBlocks)
          (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl ∧
        Cipher.cost impl ≤ K * BlockCipher.cost bc ^ d :=
  ⟨CBCI.cbcK (CBC.params secBits keyLen blockLen maxBlocks)
      (PRPSwitch.bcParams secBits' keyLen blockLen) maxBlocks, maxBlocks, fun bc hC =>
    ⟨CBCI.cbcImpl (CBC.params secBits keyLen blockLen maxBlocks)
        (PRPSwitch.bcParams secBits' keyLen blockLen) maxBlocks bc,
      CBCI.isCBCImpl_cbcImpl _ _ maxBlocks bc hC rfl
        (fun _ h => (CBC.blocks_of_isMsg h).1) (fun _ h => (CBC.blocks_of_isMsg h).2),
      CBCI.cost_cbcImpl_le _ _ maxBlocks bc⟩⟩
