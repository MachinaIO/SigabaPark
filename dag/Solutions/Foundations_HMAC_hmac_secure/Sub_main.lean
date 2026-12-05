import Theorems.Thm_Foundations_NMAC_secure
import Theorems.Thm_Foundations_HMAC_hmac_reductions_exist
import Theorems.Thm_Foundations_HMAC_hmac_impl_exists

open SigabaNeo Foundations

theorem solution (s : HMAC.Setting) (secBits' : ℕ)
    (hiv : s.iv.length = s.chainLen) (hpad : s.chainLen + s.fpad.length = s.blockLen)
    (hip : s.ipad.length = s.blockLen) (hop : s.opad.length = s.blockLen) :
    ∃ C eI F e Fn an en : ℕ, ∀ (secBitsB secBitsG secBitsN : ℕ)
      (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig) (g : Impl PRG.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      HMAC.IsKD s secBitsG hf g →
      ∃ impl : Impl PRF.sig, HMAC.IsHMAC s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + 1) * PRF.cost hb) ^ eI ∧
        PrefixFreePRF.WellFormed (HMAC.hmacParams s secBits') impl ∧
        (PRF.Secure (HMAC.botParams s secBitsB) hb → PRG.Secure (HMAC.kdParams s secBitsG) g →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsG + 1) * PRF.cost hb) ^ e) ≤
            2 ^ secBitsG →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsG + 1) * PRF.cost hb) ^ e) ≤
            2 ^ secBitsN →
          2 ^ (an * secBitsN) * (Fn * ((secBitsB + 1) * PRF.cost hb) ^ en) ≤ 2 ^ secBitsB →
          2 ^ (an * secBitsN) * (s.maxBlocks + 1) ≤ 2 ^ s.chainLen →
          VarPRF.Secure (HMAC.hmacParams s secBits') impl) := by
  obtain ⟨CN, FN, aN, eN, hNmac⟩ :=
    Foundations.NMAC.secure s.chainLen s.blockLen s.maxBlocks s.fpad hpad
  obtain ⟨FR, eR, hRed⟩ := Foundations.HMAC.hmac_reductions_exist s secBits' hiv hpad
  obtain ⟨CI, eI, hImpl⟩ := Foundations.HMAC.hmac_impl_exists s secBits' hiv hpad hip hop
  refine ⟨CI, eI, FR, eR, FN, aN, eN, fun lb lg lN hf hb g hB hwb hK => ?_⟩
  obtain ⟨impl, hI, hc⟩ := hImpl lb hf hb hB hwb
  have hl := HMAC.hlen_of_bot s lb hf hb hB hwb
  refine ⟨impl, hI, hc, HMAC.wellFormed_of_isHMAC s secBits' hf hiv hpad hip hop hl impl hI,
    fun hsB hsG p1 p2 p3 p4 => ?_⟩
  obtain ⟨implN, hIN, -, hsecN⟩ := hNmac lb lN hb hf hB hwb
  have hsN := hsecN hsB p3 p4
  have hX : 1 ≤ ((lb + lg + 1) * PRF.cost hb) ^ eR :=
    Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Machine.one_le_cost _))
  refine HMAC.hmac_secure_of_poly s lg secBits' lN (FR * ((lb + lg + 1) * PRF.cost hb) ^ eR) eR hf g
    implN impl hK hIN hI hip hop (fun a ha => hl _ a hiv ha) (fun A => ?_) hsG hsN p1 p2
  obtain ⟨B, B₃, h1, h3, c1, c3⟩ := hRed lb lg lN hf hb hB hwb A
  have e1 : FR * ((lb + lg + 1) * PRF.cost hb * A.cost) ^ eR =
      FR * ((lb + lg + 1) * PRF.cost hb) ^ eR * A.cost ^ eR := by rw [mul_pow]; ring
  refine ⟨B, B₃, h1, h3, e1 ▸ c1, c3.trans ?_⟩
  calc FR * A.cost ^ eR = FR * 1 * A.cost ^ eR := by ring
    _ ≤ FR * ((lb + lg + 1) * PRF.cost hb) ^ eR * A.cost ^ eR := by gcongr
