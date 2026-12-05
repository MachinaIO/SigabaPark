import Definitions.Def_Foundations_Impl_HMAC_Bits

open SigabaNeo Foundations

theorem Foundations.HMAC.nest_impl_exists (s : HMAC.Setting) (secBits' : ℕ)
    (hiv : s.iv.length = s.chainLen) (hpad : s.chainLen + s.fpad.length = s.blockLen) :
    ∃ C e : ℕ, ∀ (secBitsB : ℕ) (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      ∃ impl : Impl PRF.sig, HMAC.IsNest s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + 1) * PRF.cost hb) ^ e := by
  sorry
