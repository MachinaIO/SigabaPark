import Definitions.Def_Foundations_Impl_HMAC_Bits

open SigabaNeo Foundations

theorem Foundations.HMAC.nest_secure (s : HMAC.Setting) (secBits' : ℕ)
    (hiv : s.iv.length = s.chainLen) (hpad : s.chainLen + s.fpad.length = s.blockLen) :
    ∃ C eI F e Fn an en : ℕ, ∀ (secBitsB secBitsT secBitsN : ℕ)
      (hf : List Bool → List Bool → List Bool) (hb ht : Impl PRF.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      HMAC.IsTop s secBitsT hf ht →
      ∃ impl : Impl PRF.sig, HMAC.IsNest s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + 1) * PRF.cost hb) ^ eI ∧
        PrefixFreePRF.WellFormed (HMAC.nestParams s secBits') impl ∧
        (PRF.Secure (HMAC.botParams s secBitsB) hb → PRF.Secure (HMAC.topParams s secBitsT) ht →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsT →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsN →
          2 ^ (an * secBitsN) * (Fn * ((secBitsB + 1) * PRF.cost hb) ^ en) ≤ 2 ^ secBitsB →
          2 ^ (an * secBitsN) * (s.maxBlocks + 1) ≤ 2 ^ s.chainLen →
          VarPRF.Secure (HMAC.nestParams s secBits') impl) := by
  sorry
