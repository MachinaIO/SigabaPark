import Definitions.Def_Foundations_HMAC_RedUniform

open SigabaNeo Foundations

theorem solution :
    ∃ F e : ℕ, ∀ (s : HMAC.Setting) (secBits' : ℕ),
      s.iv.length = s.chainLen → s.chainLen + s.fpad.length = s.blockLen →
      ∀ (secBitsB secBitsT secBitsN : ℕ) (hf : List Bool → List Bool → List Bool)
      (hb : Impl PRF.sig), HMAC.IsBot s secBitsB hf hb →
      PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      ∀ A : Machine 1, ∃ B₁ B₂ B₃ : Machine 1,
        HMAC.TopRed1 s secBitsT (PrefixFreePRF.paramsWord (HMAC.nestParams s secBits')) hf A B₁ ∧
        HMAC.TopRed2 s secBitsT (PrefixFreePRF.paramsWord (HMAC.nestParams s secBits')) hf A B₂ ∧
        HMAC.NmacRed (HMAC.nmacBotParams s 0 secBitsN)
          (PrefixFreePRF.paramsWord (HMAC.nestParams s secBits')) A B₃ ∧
        B₁.cost ≤ F * ((secBitsB + secBitsT + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb * A.cost) ^ e ∧
        B₂.cost ≤ F * ((secBitsB + secBitsT + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb * A.cost) ^ e ∧
        B₃.cost ≤ F * ((secBitsB + secBitsT + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb * A.cost) ^ e := by
  obtain ⟨C,e,h⟩ := HMAC.RedUniform.machines
  refine ⟨C,e,?_⟩
  intro s a hiv hp b t n hf hb hB hF A
  obtain ⟨M,hM,hc⟩ := h true s a b t n hf hb A hiv hp hB hF
  let pw := HMAC.RedUniform.pw true s a
  refine ⟨HMAC.RedOuter.top1 s b hb M,HMAC.RedPrefixes.top2 s M,A.fixInput pw,
    HMAC.RedOuter.top1_law s b t pw A hf hb hiv hB hF M hM,
    HMAC.RedPrefixes.top2_law s hiv t pw hf A M hM,HMAC.RedInput.nmacRed _ _ _,?_,?_,?_⟩
  all_goals (try dsimp only [pw]); omega
