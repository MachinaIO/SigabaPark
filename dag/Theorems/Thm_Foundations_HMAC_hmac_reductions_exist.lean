import Definitions.Def_Foundations_Impl_HMAC_Bits

open SigabaNeo Foundations

theorem Foundations.HMAC.hmac_reductions_exist (s : HMAC.Setting) (secBits' : ℕ)
    (hiv : s.iv.length = s.chainLen) (hpad : s.chainLen + s.fpad.length = s.blockLen) :
    ∃ F e : ℕ, ∀ (secBitsB secBitsG secBitsN : ℕ) (hf : List Bool → List Bool → List Bool)
      (hb : Impl PRF.sig), HMAC.IsBot s secBitsB hf hb →
      PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      ∀ A : Machine 1, ∃ (B : Machine) (B₃ : Machine 1),
        HMAC.KdRed s secBitsG (PrefixFreePRF.paramsWord (HMAC.hmacParams s secBits')) hf A B ∧
        HMAC.NmacRed (HMAC.nmacBotParams s 0 secBitsN)
          (PrefixFreePRF.paramsWord (HMAC.hmacParams s secBits')) A B₃ ∧
        B.cost ≤ F * ((secBitsB + secBitsG + 1) * PRF.cost hb * A.cost) ^ e ∧
        B₃.cost ≤ F * A.cost ^ e := by
  sorry
