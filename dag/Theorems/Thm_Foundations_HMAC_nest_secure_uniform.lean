import Definitions.Def_Foundations_Impl_HMAC_Bits

open SigabaNeo Foundations

theorem Foundations.HMAC.nest_secure_uniform :
    ∃ C eI F e cN eN aN : ℕ, ∀ (s : HMAC.Setting) (secBits' : ℕ),
      s.iv.length = s.chainLen → s.chainLen + s.fpad.length = s.blockLen →
      ∀ (secBitsB secBitsT secBitsN : ℕ)
      (hf : List Bool → List Bool → List Bool) (hb ht : Impl PRF.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      HMAC.IsTop s secBitsT hf ht →
      ∃ impl : Impl PRF.sig, HMAC.IsNest s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eI ∧
        PrefixFreePRF.WellFormed (HMAC.nestParams s secBits') impl ∧
        (PRF.Secure (HMAC.botParams s secBitsB) hb → PRF.Secure (HMAC.topParams s secBitsT) ht →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsT + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsT →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsT + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsN →
          2 ^ (aN * secBitsN) * (cN * ((secBitsB + secBitsN + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eN) ≤
            2 ^ secBitsB →
          2 ^ (aN * secBitsN) ≤ 2 ^ s.chainLen →
          VarPRF.Secure (HMAC.nestParams s secBits') impl) := by
  sorry
