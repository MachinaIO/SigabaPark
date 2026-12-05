import Definitions.Def_Foundations_FDHTDFComponents

open Foundations SigabaNeo Cslib ROM FDHTDFComponents

/-- For every generated TDF key whose sampled images have the full uniform ROM law, the FDH signing and verification component calls accept every honest signature from every well-sized shared state. The KDF component has the displayed uniform cost. -/
theorem solution (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (h : ROM.Params)
    (hc : TDF.Correct p i) (pk sk m : Word) (hk : (pk,sk) ∈ (TDF.keyGen p i).support)
    (full : (TDF.samp p i pk).bind (TDF.eval p i pk) = uniformWord h.outLen)
    (s : State) (good : ROMHashImpl.Sized h s) (valid : m.length ≤ h.maxInput) :
    ROMKDF.cost (ROMHashImpl.kdf h) = ROMHashImpl.kdfCap h + 2*h.outLen + 1298 ∧
    ∀ r ∈ (sign p i h sk m s).support, ∀ v ∈ (verify p i h pk m r.1 r.2).support, v.1 = true := by
  refine ⟨ROMHashImpl.kdf_cost _,?_⟩
  intro r hr v hv
  unfold sign at hr
  obtain ⟨⟨y,state⟩,hy,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
  obtain ⟨x,hx,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
  change r ∈ (PMF.pure (x,state)).support at hr
  rw [PMF.mem_support_pure_iff] at hr
  subst r
  rw [digest_eq h m s valid good] at hy
  have size := ROMHashImpl.reply_size h false m s valid good (y,state) hy
  have reached : y ∈ ((TDF.samp p i pk).bind (TDF.eval p i pk)).support := by
    rw [full]
    exact BitString.mem_support_uniformList_iff.mpr size.1
  obtain ⟨x₀,h₀,he⟩ := (PMF.mem_support_bind_iff ..).mp reached
  have inv := TDFExchange.invert_eq p i hc pk sk x₀ y hk h₀ he
  rw [inv,PMF.mem_support_pure_iff] at hx
  subst x
  have hit := stored h m s valid (y,state) hy
  unfold verify at hv
  simp only [Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure] at hv
  simp only [eval_point p i pk x₀ y he,PMF.pure_bind,digest_eq h m state valid size.2,
    hash_hit _ _ _ _ _ valid hit,PMF.mem_support_pure_iff] at hv
  simp [hv]
