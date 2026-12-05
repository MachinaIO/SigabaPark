import Definitions.Def_Foundations_HMAC_FixedSettingBounds
import Theorems.Thm_Foundations_HMAC_hmac_impl_exists_uniform

open SigabaNeo Foundations

theorem solution (s : HMAC.Setting) (secBits' : ℕ)
    (hiv : s.iv.length = s.chainLen) (hpad : s.chainLen + s.fpad.length = s.blockLen)
    (hip : s.ipad.length = s.blockLen) (hop : s.opad.length = s.blockLen) :
    ∃ C e : ℕ, ∀ (secBitsB : ℕ) (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig),
      HMAC.IsBot s secBitsB hf hb → PRF.WellFormed (HMAC.botParams s secBitsB) hb →
      ∃ impl : Impl PRF.sig, HMAC.IsHMAC s secBits' hf impl ∧
        PRF.cost impl ≤ C * ((secBitsB + 1) * PRF.cost hb) ^ e := by
  let d := secBits' + s.chainLen + s.blockLen + s.maxBlocks
  obtain ⟨C,e,h⟩ := HMAC.hmac_impl_exists_uniform
  refine ⟨C*(d+1)^e+0,e+1,?_⟩
  intro b hf hb hB hF
  obtain ⟨impl,hi,hc⟩ := h s secBits' hiv hpad hip hop b hf hb hB hF
  refine ⟨impl,hi,hc.trans ?_⟩
  simpa only [d,Nat.add_assoc] using HMAC.FixedSettingBounds.absorb C d e 0 b (PRF.cost hb)
    (hb.machine PRF.Alg.eval).one_le_cost
