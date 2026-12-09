import Definitions.Def_Foundations_HMAC_FixedSettingBounds

open SigabaNeo Foundations

theorem solution (s : HMAC.Setting) (secBits' : ℕ)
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
  let d := secBits' + s.chainLen + s.blockLen + s.maxBlocks
  let pw := HMAC.RedUniform.pw true s secBits'
  let J := (pw.length+2)*(pw.length+3)
  obtain ⟨C,e,h⟩ := HMAC.RedUniform.machines
  refine ⟨C*(d+1)^e+J,e+1,?_⟩
  intro b g n hf hb hB hF A
  obtain ⟨M,hM,hc⟩ := h true s secBits' b 0 0 hf hb A hiv hpad hB hF
  have hz : 1≤PRF.cost hb*A.cost := Nat.mul_pos (hb.machine PRF.Alg.eval).one_le_cost A.one_le_cost
  have h' := HMAC.FixedSettingBounds.absorb C d e J b (PRF.cost hb*A.cost) hz
  simp only [d,Nat.add_zero,Nat.add_assoc,← Nat.mul_assoc] at hc h' ⊢
  refine ⟨HMAC.RedOuter.top1 s b hb M,HMAC.RedPrefixes.top2 s M,A.fixInput pw,
    HMAC.RedOuter.top1_law s b g pw A hf hb hiv hB hF M hM,
    HMAC.RedPrefixes.top2_law s hiv g pw hf A M hM,HMAC.RedInput.nmacRed _ _ _,?_,?_,?_⟩
  · exact (show (HMAC.RedOuter.top1 s b hb M).cost ≤ _ from (by omega : _ ≤ _)).trans h'
  · exact (show (HMAC.RedPrefixes.top2 s M).cost ≤ _ from (by omega : _ ≤ _)).trans h'
  · simpa only [d, Nat.add_assoc] using
      (HMAC.RedInput.nmacRed_cost pw A).trans (HMAC.FixedSettingBounds.forward C d e J A.cost A.one_le_cost)
