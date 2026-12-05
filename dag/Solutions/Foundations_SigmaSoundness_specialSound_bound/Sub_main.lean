import Definitions.Def_Foundations_SigmaSoundness

open Foundations SigabaNeo

theorem solution
    (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (impl : Impl SigmaProtocol.sig)
    (hs : SigmaProtocol.SpecialSound R p impl) (A : PMF (SigmaSoundness.Strategy R)) :
    SigmaSoundness.game p impl A true ≤ (2 ^ p.chalLen : ENNReal)⁻¹ := by
  classical
  unfold SigmaSoundness.game
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' a, A a * (2 ^ p.chalLen : ENNReal)⁻¹ := by
      apply tsum_le_tsum
      intro a
      apply mul_le_mul_right
      rw [Cslib.BitString.uniformList_map_apply]
      have hc : (Finset.univ.filter fun r : Fin p.chalLen → Bool =>
          SigmaSoundness.wins p impl a (List.ofFn r) = true).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro r hr s hss
        apply List.ofFn_injective
        by_contra hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SigmaSoundness.wins,
          decide_eq_true_eq] at hr hss
        obtain ⟨w, hw⟩ := (SigmaProtocol.extract p impl a.statement a.commitment
          (List.ofFn r) (a.respond _) (List.ofFn s) (a.respond _)).support_nonempty
        obtain ⟨x, _, hx⟩ := hs _ _ _ _ _ _ List.length_ofFn List.length_ofFn
          hne hr.2 hss.2 w hw
        exact hr.1 ⟨x, hx⟩
      simpa only [div_eq_mul_inv, one_mul] using
        (mul_le_mul_left (show ((Finset.univ.filter fun r : Fin p.chalLen → Bool =>
          SigmaSoundness.wins p impl a (List.ofFn r) = true).card : ENNReal) ≤ 1 by
            exact_mod_cast hc) (2 ^ p.chalLen : ENNReal)⁻¹)
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
