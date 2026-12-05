import Definitions.Def_Foundations_HMAC_UniformMachines

open SigabaNeo Foundations

theorem solution :
    ∃ C e : ℕ, ∀ (s : HMAC.Setting) (secBits' : ℕ),
      s.iv.length = s.chainLen → s.chainLen + s.fpad.length = s.blockLen →
      s.ipad.length = s.blockLen → s.opad.length = s.blockLen →
      ∀ (secBitsB : ℕ) (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      ∃ impl : Impl PRF.sig, HMAC.IsHMAC s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e := by

  obtain ⟨C,e,h⟩ := NMAC.Tape.family
  refine ⟨C,e,?_⟩
  intro s s' hiv hp hip hop sb F f hc hf
  let tag := PrefixFreePRF.paramsWord (HMAC.hmacParams s s')
  have htag : tag.length ≤ 12*(sb+s'+s.chainLen+s.blockLen+s.maxBlocks+1) := by
    simp [tag,PrefixFreePRF.paramsWord,HMAC.hmacParams,
      MerkleDamgard.MDL.length_encodeTuple,unary]; omega
  obtain ⟨m,hm,hcost⟩ := h true true sb s' s.chainLen s.blockLen s.maxBlocks s.blockLen
    tag s.iv s.fpad s.ipad s.opad f F hiv (by simp) hp hiv.le (by omega)
    (by omega) (by omega) (by simp [hip,hop]) htag hc hf
  exact ⟨m,fun k xs hk hx => hm k xs hk hx.1 hx.2,hcost⟩
