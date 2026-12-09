import Definitions.Def_Foundations_HMAC_UniformMachines

open SigabaNeo Foundations

theorem solution :
    ∃ C e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (fpad : List Bool)
      (f : Impl PRF.sig) (F' : List Bool → List Bool → List Bool),
      kappa + fpad.length = n →
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∃ impl : Impl PRF.sig, NMAC.IsNMAC (NMAC.prfP secBits kappa n) ell secBits' fpad F' impl ∧
        PRF.cost impl ≤ C * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f) ^ e := by

  obtain ⟨C,e,h⟩ := NMAC.Tape.family
  refine ⟨C,e,?_⟩
  intro κ n ell s s' pad f F hp hc hf
  let tag := PrefixFreePRF.paramsWord (NMAC.nmacParams (NMAC.prfP s κ n) ell s')
  have htag : tag.length ≤ 12*(s+s'+κ+n+ell+1) := by
    simp [tag, PrefixFreePRF.paramsWord,NMAC.nmacParams,NMAC.prfP,
      MerkleDamgard.MDL.length_encodeTuple,unary]; omega
  obtain ⟨m,hm,hcost⟩ := h false false s s' κ n ell κ tag [] pad [] [] f F rfl
    (by simp) hp (by simp) (by omega) (by simp) (by simp) (by simp) htag hc hf
  exact ⟨m,fun k xs hk hx => hm k xs hk hx.1 hx.2,hcost⟩
