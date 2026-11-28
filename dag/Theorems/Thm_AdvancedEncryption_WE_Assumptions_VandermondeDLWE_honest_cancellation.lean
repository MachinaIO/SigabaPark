import Definitions.Def_WE_VandermondeDLWE

theorem AdvancedEncryption.WE.Assumptions.VandermondeDLWE.honest_cancellation
    (p : AdvancedEncryption.WE.Assumptions.DecomposedLWE.Params)
    (s : Fin p.k → ZMod p.q) (c : Fin p.t → ZMod p.q) (l : Fin p.n) :
    ((∀ i : Fin p.t, c i = 0) →
      ∀ r : ZMod p.q,
        AdvancedEncryption.WE.Assumptions.VandermondeDLWE.weightedDiagonalSum p r s c l = 0) ∧
    (p.q.Prime →
      (∃ i : Fin p.t, c i ≠ 0) →
      (∑ a : Fin p.k, s a * AdvancedEncryption.WE.Assumptions.DecomposedLWE.gadget p a l) ≠ 0 →
      (Finset.univ.filter fun r : ZMod p.q =>
        AdvancedEncryption.WE.Assumptions.VandermondeDLWE.weightedDiagonalSum p r s c l = 0).card ≤
          p.t - 1) := by
  sorry
