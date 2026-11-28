import Definitions.Def_WE_VandermondeDLWE
import Mathlib

theorem solution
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
  constructor
  · intro hc r
    simp [AdvancedEncryption.WE.Assumptions.VandermondeDLWE.weightedDiagonalSum, hc]
  · intro hq hcnz hg
    haveI : Fact p.q.Prime := ⟨hq⟩
    let g : ZMod p.q :=
      ∑ a : Fin p.k, s a * AdvancedEncryption.WE.Assumptions.DecomposedLWE.gadget p a l
    have hfactor : ∀ r : ZMod p.q,
        AdvancedEncryption.WE.Assumptions.VandermondeDLWE.weightedDiagonalSum p r s c l =
          (∑ i : Fin p.t, c i * r ^ i.val) * g := by
      intro r
      rw [AdvancedEncryption.WE.Assumptions.VandermondeDLWE.weightedDiagonalSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (mul_assoc (c i) (r ^ i.val) g).symm
    let P : Polynomial (ZMod p.q) := ∑ i : Fin p.t, Polynomial.monomial i.val (c i)
    have heval : ∀ r : ZMod p.q, P.eval r = ∑ i : Fin p.t, c i * r ^ i.val := by
      intro r
      simp [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    obtain ⟨i₀, hi₀⟩ := hcnz
    have hcoeff : P.coeff i₀.val = c i₀ := by
      simp only [P, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hne
        simp [Fin.val_injective.ne hne]
      · simp
    have hPnz : P ≠ 0 := by
      intro hP
      apply hi₀
      simpa [hP] using hcoeff.symm
    have hdeg : P.natDegree ≤ p.t - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      refine (Polynomial.natDegree_monomial_le _).trans ?_
      have hi := i.isLt
      omega
    have hsub : (Finset.univ.filter fun r : ZMod p.q =>
        AdvancedEncryption.WE.Assumptions.VandermondeDLWE.weightedDiagonalSum p r s c l = 0) ⊆
        P.roots.toFinset := by
      intro r hr
      have hzero := (Finset.mem_filter.mp hr).2
      rw [hfactor r, mul_eq_zero] at hzero
      have hPzero : P.eval r = 0 := by
        rw [heval r]
        exact hzero.resolve_right hg
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPnz).mpr hPzero)
    exact (Finset.card_le_card hsub).trans
      (P.roots.toFinset_card_le.trans ((Polynomial.card_roots' P).trans hdeg))
