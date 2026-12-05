import Definitions.Def_Foundations_Impl_HMAC_Bits

open SigabaNeo Foundations

theorem Foundations.HMAC.hmac_impl_exists_uniform :
    ∃ C e : ℕ, ∀ (s : HMAC.Setting) (secBits' : ℕ),
      s.iv.length = s.chainLen → s.chainLen + s.fpad.length = s.blockLen →
      s.ipad.length = s.blockLen → s.opad.length = s.blockLen →
      ∀ (secBitsB : ℕ) (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      ∃ impl : Impl PRF.sig, HMAC.IsHMAC s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e := by
  sorry
