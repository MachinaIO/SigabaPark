import Definitions.Def_Foundations_MerkleDamgard_LoopCost

open SigabaNeo Foundations Foundations.MerkleDamgard

private theorem prob_pure_len (a : List Bool) (n : ℕ) :
    prob (PMF.pure a) (fun h => h.length = n) = if a.length = n then 1 else 0 := by
  unfold prob
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases ha : a.length = n <;> simp [ha]

theorem solution (q : MerkleDamgard.Params) (hq : q.Valid)
    (hn : 0 < q.chainLen) (k secBits : ℕ) :
    ∃ C : ℕ, ∀ (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool),
      MerkleDamgard.CompressesBy q k implh f →
      CRHash.WellDefined (MerkleDamgard.hParams q k) implh →
      ∃ implMD : Impl CRHash.sig, MerkleDamgard.IsMD q k secBits implh implMD f ∧
        CRHash.cost implMD ≤ C * CRHash.cost implh ^ 10 := by
  obtain ⟨C, hC⟩ := MDL.cost_mdLoopImpl_le q k secBits
  refine ⟨C, fun implh f hc hwd => ⟨MDL.mdLoopImpl q k secBits implh, ?_, hC implh⟩⟩
  have hfl : ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ x : List Bool,
      x.length = q.chainLen + q.blockLen → (f Λ x).length = q.chainLen := by
    intro Λ hΛ x hx
    have h := hwd Λ x hΛ (by simp [CRHash.IsMsg, HasLen, hParams, hx])
    rw [hc Λ hΛ x hx, prob_pure_len] at h
    by_contra hne
    rw [ite_eq_right (by simpa [hParams] using hne)] at h
    norm_num at h
  exact MDL.isMD_mdLoopImpl q k secBits hq hn implh f hc hfl
