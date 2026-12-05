import Theorems.Thm_Foundations_NMAC_secure_uniform
import Theorems.Thm_Foundations_HMAC_hmac_reductions_exist_uniform
import Theorems.Thm_Foundations_HMAC_hmac_impl_exists_uniform

open SigabaNeo Foundations

theorem solution :
    ∃ C eI F e cN eN aN : ℕ, ∀ (s : HMAC.Setting) (secBits' : ℕ),
      s.iv.length = s.chainLen → s.chainLen + s.fpad.length = s.blockLen →
      s.ipad.length = s.blockLen → s.opad.length = s.blockLen →
      ∀ (secBitsB secBitsG secBitsN : ℕ)
      (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig) (g : Impl PRG.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      HMAC.IsKD s secBitsG hf g →
      ∃ impl : Impl PRF.sig, HMAC.IsHMAC s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eI ∧
        PrefixFreePRF.WellFormed (HMAC.hmacParams s secBits') impl ∧
        (PRF.Secure (HMAC.botParams s secBitsB) hb → PRG.Secure (HMAC.kdParams s secBitsG) g →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsG + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsG →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsG + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsN →
          2 ^ (aN * secBitsN) * (cN * ((secBitsB + secBitsN + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eN) ≤
            2 ^ secBitsB →
          2 ^ (aN * secBitsN) ≤ 2 ^ s.chainLen →
          VarPRF.Secure (HMAC.hmacParams s secBits') impl) := by
  obtain ⟨CN, eIN, cN, eN, aN, hNmac⟩ := Foundations.NMAC.secure_uniform
  obtain ⟨FR, eR, hRed⟩ := Foundations.HMAC.hmac_reductions_exist_uniform
  obtain ⟨CI, eI, hImpl⟩ := Foundations.HMAC.hmac_impl_exists_uniform
  refine ⟨CI, eI, FR, eR, cN, eN, aN,
    fun s secBits' hiv hpad hip hop lb lg lN hf hb g hB hwb hK => ?_⟩
  obtain ⟨impl, hI, hc⟩ := hImpl s secBits' hiv hpad hip hop lb hf hb hB hwb
  have hl := HMAC.hlen_of_bot s lb hf hb hB hwb
  refine ⟨impl, hI, hc, HMAC.wellFormed_of_isHMAC s secBits' hf hiv hpad hip hop hl impl hI,
    fun hsB hsG p1 p2 p3 p4 => ?_⟩
  obtain ⟨implN, hIN, -, hsecN⟩ :=
    hNmac s.chainLen s.blockLen s.maxBlocks lb lN s.fpad hb hf hpad hB hwb
  have hsN := hsecN hsB p3 p4
  refine HMAC.hmac_secure_of_poly s lg secBits' lN
    (FR * ((lb + lg + lN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eR) eR hf g
    implN impl hK hIN hI hip hop (fun a ha => hl _ a hiv ha) (fun A => ?_) hsG hsN p1 p2
  obtain ⟨B, B₃, h1, h3, c1, c3⟩ := hRed s secBits' hiv hpad hip hop lb lg lN hf hb hB hwb A
  have e1 : FR * ((lb + lg + lN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb * A.cost) ^ eR =
      FR * ((lb + lg + lN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eR * A.cost ^ eR := by
    rw [mul_pow]; ring
  exact ⟨B, B₃, h1, h3, e1 ▸ c1, e1 ▸ c3⟩
