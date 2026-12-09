import Definitions.Def_Foundations_Impl_HMAC_Bits

open SigabaNeo Foundations

theorem Foundations.HMAC.nest_reductions_exist (s : HMAC.Setting) (secBits' : ℕ)
    (hiv : s.iv.length = s.chainLen) (hpad : s.chainLen + s.fpad.length = s.blockLen) :
    ∃ F e : ℕ, ∀ (secBitsB secBitsT secBitsN : ℕ) (hf : List Bool → List Bool → List Bool)
      (hb : Impl PRF.sig), HMAC.IsBot s secBitsB hf hb →
      PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      ∀ A : Machine 1, ∃ B₁ B₂ B₃ : Machine 1,
        HMAC.TopRed1 s secBitsT (PrefixFreePRF.paramsWord (HMAC.nestParams s secBits')) hf A B₁ ∧
        HMAC.TopRed2 s secBitsT (PrefixFreePRF.paramsWord (HMAC.nestParams s secBits')) hf A B₂ ∧
        HMAC.NmacRed (HMAC.nmacBotParams s 0 secBitsN)
          (PrefixFreePRF.paramsWord (HMAC.nestParams s secBits')) A B₃ ∧
        B₁.cost ≤ F * ((secBitsB + 1) * PRF.cost hb * A.cost) ^ e ∧
        B₂.cost ≤ F * ((secBitsB + 1) * PRF.cost hb * A.cost) ^ e ∧
        B₃.cost ≤ F * A.cost ^ e := by
  sorry
