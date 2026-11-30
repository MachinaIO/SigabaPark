import Definitions.Def_Foundations_HMAC_FixedSettingBounds

open SigabaNeo Foundations

theorem solution (s : HMAC.Setting) (secBits' : ℕ)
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
  let d := secBits' + s.chainLen + s.blockLen + s.maxBlocks
  let pw := HMAC.RedUniform.pw false s secBits'
  let J := (pw.length+2)*(pw.length+3)
  obtain ⟨C,e,h⟩ := HMAC.RedUniform.machines
  refine ⟨C*(d+1)^e+J,e+1,?_⟩
  intro b g n hf hb hB hF A
  obtain ⟨M,hM,hc⟩ := h false s secBits' b g 0 hf hb A hiv hpad hB hF
  have hz : 1≤PRF.cost hb*A.cost := Nat.mul_pos (hb.machine PRF.Alg.eval).one_le_cost A.one_le_cost
  have h' := HMAC.FixedSettingBounds.absorb C d e J (b+g) (PRF.cost hb*A.cost) hz
  simp only [d,Nat.add_zero,Nat.add_assoc,← Nat.mul_assoc] at hc h' ⊢
  refine ⟨HMAC.RedPrefixes.kd s g M,A.fixInput pw,HMAC.RedPrefixes.kd_law s g pw hf A M hM,
    HMAC.RedInput.nmacRed _ _ _,?_,?_⟩
  · exact (show (HMAC.RedPrefixes.kd s g M).cost ≤ _ from (by omega : _ ≤ _)).trans h'
  · simpa only [d, Nat.add_assoc] using
      (HMAC.RedInput.nmacRed_cost pw A).trans (HMAC.FixedSettingBounds.forward C d e J A.cost A.one_le_cost)
