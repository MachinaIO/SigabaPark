import Theorems.Thm_Foundations_NMAC_secure
import Theorems.Thm_Foundations_HMAC_nest_reductions_exist
import Theorems.Thm_Foundations_HMAC_nest_impl_exists

open SigabaNeo Foundations

theorem solution (s : HMAC.Setting) (secBits' : ℕ)
    (hiv : s.iv.length = s.chainLen) (hpad : s.chainLen + s.fpad.length = s.blockLen) :
    ∃ C eI F e Fn an en : ℕ, ∀ (secBitsB secBitsT secBitsN : ℕ)
      (hf : List Bool → List Bool → List Bool) (hb ht : Impl PRF.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      HMAC.IsTop s secBitsT hf ht →
      ∃ impl : Impl PRF.sig, HMAC.IsNest s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + 1) * PRF.cost hb) ^ eI ∧
        PrefixFreePRF.WellFormed (HMAC.nestParams s secBits') impl ∧
        (PRF.Secure (HMAC.botParams s secBitsB) hb → PRF.Secure (HMAC.topParams s secBitsT) ht →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsT →
          2 ^ ((e + 1) * secBits' + 4) * (F * ((secBitsB + 1) * PRF.cost hb) ^ e) ≤ 2 ^ secBitsN →
          2 ^ (an * secBitsN) * (Fn * ((secBitsB + 1) * PRF.cost hb) ^ en) ≤ 2 ^ secBitsB →
          2 ^ (an * secBitsN) * (s.maxBlocks + 1) ≤ 2 ^ s.chainLen →
          VarPRF.Secure (HMAC.nestParams s secBits') impl) := by
  obtain ⟨CN, FN, aN, eN, hNmac⟩ :=
    Foundations.NMAC.secure s.chainLen s.blockLen s.maxBlocks s.fpad hpad
  obtain ⟨FR, eR, hRed⟩ := Foundations.HMAC.nest_reductions_exist s secBits' hiv hpad
  obtain ⟨CI, eI, hImpl⟩ := Foundations.HMAC.nest_impl_exists s secBits' hiv hpad
  refine ⟨CI, eI, FR, eR, FN, aN, eN, fun lb lt lN hf hb ht hB hwb hT => ?_⟩
  obtain ⟨impl, hI, hc⟩ := hImpl lb hf hb hB hwb
  have hl := HMAC.hlen_of_bot s lb hf hb hB hwb
  refine ⟨impl, hI, hc, HMAC.wellFormed_of_isNest s secBits' hf hiv hpad hl impl hI,
    fun hsB hsT p1 p2 p3 p4 => ?_⟩
  obtain ⟨implN, hIN, -, hsecN⟩ := hNmac lb lN hb hf hB hwb
  have hsN := hsecN hsB p3 p4
  have hX : 1 ≤ ((lb + 1) * PRF.cost hb) ^ eR :=
    Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Machine.one_le_cost _))
  refine HMAC.nest_secure_of_poly s lt secBits' lN (FR * ((lb + 1) * PRF.cost hb) ^ eR) eR hf ht
    implN impl hT hIN hI (fun a ha => hl _ a hiv ha) (fun A => ?_) hsT hsN p1 p2
  obtain ⟨B₁, B₂, B₃, h1, h2, h3, c1, c2, c3⟩ := hRed lb lt lN hf hb hB hwb A
  have e1 : FR * ((lb + 1) * PRF.cost hb * A.cost) ^ eR =
      FR * ((lb + 1) * PRF.cost hb) ^ eR * A.cost ^ eR := by rw [mul_pow]; ring
  refine ⟨B₁, B₂, B₃, h1, h2, h3, e1 ▸ c1, e1 ▸ c2, c3.trans ?_⟩
  calc FR * A.cost ^ eR = FR * 1 * A.cost ^ eR := by ring
    _ ≤ FR * ((lb + 1) * PRF.cost hb) ^ eR * A.cost ^ eR := by gcongr
