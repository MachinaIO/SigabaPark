import Definitions.Def_Foundations_Impl_HMAC_Bits

open SigabaNeo Foundations

theorem Foundations.HMAC.hmac_secure (s : HMAC.Setting) (secBits' : ℕ)
    (hiv : s.iv.length = s.chainLen) (hpad : s.chainLen + s.fpad.length = s.blockLen)
    (hip : s.ipad.length = s.blockLen) (hop : s.opad.length = s.blockLen) :
    ∃ C eI F e Fn an en : ℕ, ∀ (secBitsB secBitsG secBitsN : ℕ)
      (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig) (g : Impl PRG.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      HMAC.IsKD s secBitsG hf g →
      ∃ impl : Impl PRF.sig, HMAC.IsHMAC s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + 1) * PRF.cost hb) ^ eI ∧
        PrefixFreePRF.WellFormed (HMAC.hmacParams s secBits') impl ∧
        (PRF.Secure (HMAC.botParams s secBitsB) hb → PRG.Secure (HMAC.kdParams s secBitsG) g →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsG + 1) * PRF.cost hb) ^ e) ≤
            2 ^ secBitsG →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsG + 1) * PRF.cost hb) ^ e) ≤
            2 ^ secBitsN →
          2 ^ (an * secBitsN) * (Fn * ((secBitsB + 1) * PRF.cost hb) ^ en) ≤ 2 ^ secBitsB →
          2 ^ (an * secBitsN) * (s.maxBlocks + 1) ≤ 2 ^ s.chainLen →
          VarPRF.Secure (HMAC.hmacParams s secBits') impl) := by
  sorry
