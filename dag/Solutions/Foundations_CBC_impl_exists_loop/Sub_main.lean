import Definitions.Def_Foundations_CBC_LoopImpl

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen maxBlocks : ℕ) :
    ∃ K : ℕ, ∀ bc : Impl BlockCipher.sig,
      BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
      ∃ impl : Impl Cipher.sig,
        CBC.IsCBCImpl (CBC.params secBits keyLen blockLen maxBlocks)
          (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl ∧
        Cipher.cost impl ≤ K * BlockCipher.cost bc ^ 6 :=
  ⟨CBCL.cbcLK (CBC.params secBits keyLen blockLen maxBlocks)
      (PRPSwitch.bcParams secBits' keyLen blockLen) maxBlocks, fun bc hC =>
    ⟨CBCL.cbcLoopImpl (CBC.params secBits keyLen blockLen maxBlocks)
        (PRPSwitch.bcParams secBits' keyLen blockLen) maxBlocks bc,
      CBCL.isCBCImpl_cbcLoopImpl _ _ maxBlocks bc hC rfl
        (fun _ h => (CBC.blocks_of_isMsg h).1) (fun _ h => (CBC.blocks_of_isMsg h).2),
      CBCL.cost_cbcLoopImpl_le _ _ maxBlocks bc⟩⟩
