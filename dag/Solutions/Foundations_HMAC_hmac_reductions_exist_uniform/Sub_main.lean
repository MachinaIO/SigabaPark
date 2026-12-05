import Definitions.Def_Foundations_HMAC_RedUniform

open SigabaNeo Foundations

theorem solution :
    ∃ F e : ℕ, ∀ (s : HMAC.Setting) (secBits' : ℕ),
      s.iv.length = s.chainLen → s.chainLen + s.fpad.length = s.blockLen →
      s.ipad.length = s.blockLen → s.opad.length = s.blockLen →
      ∀ (secBitsB secBitsG secBitsN : ℕ) (hf : List Bool → List Bool → List Bool)
      (hb : Impl PRF.sig), HMAC.IsBot s secBitsB hf hb →
      PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      ∀ A : Machine 1, ∃ (B : Machine) (B₃ : Machine 1),
        HMAC.KdRed s secBitsG (PrefixFreePRF.paramsWord (HMAC.hmacParams s secBits')) hf A B ∧
        HMAC.NmacRed (HMAC.nmacBotParams s 0 secBitsN)
          (PrefixFreePRF.paramsWord (HMAC.hmacParams s secBits')) A B₃ ∧
        B.cost ≤ F * ((secBitsB + secBitsG + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb * A.cost) ^ e ∧
        B₃.cost ≤ F * ((secBitsB + secBitsG + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb * A.cost) ^ e := by
  obtain ⟨C,e,h⟩ := HMAC.RedUniform.machines
  refine ⟨C,e,?_⟩
  intro s a hiv hp _ _ b g n hf hb hB hF A
  obtain ⟨M,hM,hc⟩ := h false s a b g n hf hb A hiv hp hB hF
  let pw := HMAC.RedUniform.pw false s a
  refine ⟨HMAC.RedPrefixes.kd s g M,A.fixInput pw,HMAC.RedPrefixes.kd_law s g pw hf A M hM,
    HMAC.RedInput.nmacRed _ _ _,?_,?_⟩
  all_goals (try dsimp only [pw]); omega
