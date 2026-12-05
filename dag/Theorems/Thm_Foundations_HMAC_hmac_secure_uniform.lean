import Definitions.Def_Foundations_Impl_HMAC_Bits

open SigabaNeo Foundations

theorem Foundations.HMAC.hmac_secure_uniform :
    ∃ C eI F e cN eN aN : ℕ, ∀ (s : HMAC.Setting) (secBits' : ℕ),
      s.iv.length = s.chainLen → s.chainLen + s.fpad.length = s.blockLen →
      s.ipad.length = s.blockLen → s.opad.length = s.blockLen →
      ∀ (secBitsB secBitsG secBitsN : ℕ)
      (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig) (g : Impl PRG.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      HMAC.IsKD s secBitsG hf g →
      ∃ impl : Impl PRF.sig, HMAC.IsHMAC s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eI ∧
        PrefixFreePRF.WellFormed (HMAC.hmacParams s secBits') impl ∧
        (PRF.Secure (HMAC.botParams s secBitsB) hb → PRG.Secure (HMAC.kdParams s secBitsG) g →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsG + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsG →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsG + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsN →
          2 ^ (aN * secBitsN) * (cN * ((secBitsB + secBitsN + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eN) ≤
            2 ^ secBitsB →
          2 ^ (aN * secBitsN) ≤ 2 ^ s.chainLen →
          VarPRF.Secure (HMAC.hmacParams s secBits') impl) := by
  sorry
