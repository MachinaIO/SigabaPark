import Definitions.Def_Foundations_CTR_Impl

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ) :
    ∃ K d : ℕ, ∀ f : Impl PRF.sig,
      PRF.WellFormed (CTR.prfParams secBits' keyLen blockLen outLen) f →
      ∃ impl : Impl Cipher.sig,
        CTR.IsCTRImpl (CTR.params secBits keyLen outLen maxBlocks)
          (CTR.prfParams secBits' keyLen blockLen outLen) f impl ∧
        Cipher.cost impl ≤ K * PRF.cost f ^ d :=
  ⟨CTRI.ctrK (CTR.params secBits keyLen outLen maxBlocks)
      (CTR.prfParams secBits' keyLen blockLen outLen) maxBlocks, maxBlocks, fun f hWF =>
    ⟨CTRI.ctrImpl (CTR.params secBits keyLen outLen maxBlocks)
        (CTR.prfParams secBits' keyLen blockLen outLen) maxBlocks f,
      CTRI.isCTRImpl_ctrImpl _ _ maxBlocks f hWF rfl
        (fun _ h => (CTR.blocks_of_isMsg h).1) (fun _ h => (CTR.blocks_of_isMsg h).2),
      CTRI.cost_ctrImpl_le _ _ maxBlocks f⟩⟩
