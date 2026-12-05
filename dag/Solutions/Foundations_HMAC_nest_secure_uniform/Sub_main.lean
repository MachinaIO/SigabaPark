import Theorems.Thm_Foundations_NMAC_secure_uniform
import Theorems.Thm_Foundations_HMAC_nest_reductions_exist_uniform
import Theorems.Thm_Foundations_HMAC_nest_impl_exists_uniform

open SigabaNeo Foundations

theorem solution :
    ∃ C eI F e cN eN aN : ℕ, ∀ (s : HMAC.Setting) (secBits' : ℕ),
      s.iv.length = s.chainLen → s.chainLen + s.fpad.length = s.blockLen →
      ∀ (secBitsB secBitsT secBitsN : ℕ)
      (hf : List Bool → List Bool → List Bool) (hb ht : Impl PRF.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      HMAC.IsTop s secBitsT hf ht →
      ∃ impl : Impl PRF.sig, HMAC.IsNest s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eI ∧
        PrefixFreePRF.WellFormed (HMAC.nestParams s secBits') impl ∧
        (PRF.Secure (HMAC.botParams s secBitsB) hb → PRF.Secure (HMAC.topParams s secBitsT) ht →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsT + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsT →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + secBitsT + secBitsN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsN →
          2 ^ (aN * secBitsN) * (cN * ((secBitsB + secBitsN + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eN) ≤
            2 ^ secBitsB →
          2 ^ (aN * secBitsN) ≤ 2 ^ s.chainLen →
          VarPRF.Secure (HMAC.nestParams s secBits') impl) := by
  obtain ⟨CN, eIN, cN, eN, aN, hNmac⟩ := Foundations.NMAC.secure_uniform
  obtain ⟨FR, eR, hRed⟩ := Foundations.HMAC.nest_reductions_exist_uniform
  obtain ⟨CI, eI, hImpl⟩ := Foundations.HMAC.nest_impl_exists_uniform
  refine ⟨CI, eI, FR, eR, cN, eN, aN, fun s secBits' hiv hpad lb lt lN hf hb ht hB hwb hT => ?_⟩
  obtain ⟨impl, hI, hc⟩ := hImpl s secBits' hiv hpad lb hf hb hB hwb
  have hl := HMAC.hlen_of_bot s lb hf hb hB hwb
  refine ⟨impl, hI, hc, HMAC.wellFormed_of_isNest s secBits' hf hiv hpad hl impl hI,
    fun hsB hsT p1 p2 p3 p4 => ?_⟩
  obtain ⟨implN, hIN, -, hsecN⟩ :=
    hNmac s.chainLen s.blockLen s.maxBlocks lb lN s.fpad hb hf hpad hB hwb
  have hsN := hsecN hsB p3 p4
  refine HMAC.nest_secure_of_poly s lt secBits' lN
    (FR * ((lb + lt + lN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eR) eR hf ht
    implN impl hT hIN hI (fun a ha => hl _ a hiv ha) (fun A => ?_) hsT hsN p1 p2
  obtain ⟨B₁, B₂, B₃, h1, h2, h3, c1, c2, c3⟩ := hRed s secBits' hiv hpad lb lt lN hf hb hB hwb A
  have e1 : FR * ((lb + lt + lN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb * A.cost) ^ eR =
      FR * ((lb + lt + lN + secBits' + s.chainLen + s.blockLen + s.maxBlocks + 1) * PRF.cost hb) ^ eR * A.cost ^ eR := by
    rw [mul_pow]; ring
  exact ⟨B₁, B₂, B₃, h1, h2, h3, e1 ▸ c1, e1 ▸ c2, e1 ▸ c3⟩
