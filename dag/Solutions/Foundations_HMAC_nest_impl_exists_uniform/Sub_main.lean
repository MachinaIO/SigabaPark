import Definitions.Def_Foundations_HMAC_UniformMachines

open SigabaNeo Foundations

theorem solution :
    ∃ C e : ℕ, ∀ (s : HMAC.Setting) (secBits' : ℕ),
      s.iv.length = s.chainLen → s.chainLen + s.fpad.length = s.blockLen →
      ∀ (secBitsB : ℕ) (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      ∃ impl : Impl PRF.sig, HMAC.IsNest s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e := by

  obtain ⟨C,e,h⟩ := NMAC.Tape.family
  refine ⟨C,e,?_⟩
  intro s s' hiv hp sb F f hc hf
  let tag := PrefixFreePRF.paramsWord (HMAC.nestParams s s')
  have htag : tag.length ≤ 12*(sb+s'+s.chainLen+s.blockLen+s.maxBlocks+1) := by
    simp [tag,PrefixFreePRF.paramsWord,HMAC.nestParams,
      MerkleDamgard.MDL.length_encodeTuple,unary]; omega
  obtain ⟨m,hm,hcost⟩ := h false true sb s' s.chainLen s.blockLen s.maxBlocks s.blockLen
    tag s.iv s.fpad [] [] f F hiv (by simp) hp hiv.le (by omega)
    (by simp) (by simp) (by simp) htag hc hf
  exact ⟨m,fun k xs hk hx => hm k xs hk hx.1 hx.2,hcost⟩
