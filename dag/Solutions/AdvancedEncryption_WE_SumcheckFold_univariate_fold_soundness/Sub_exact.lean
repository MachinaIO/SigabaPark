import Definitions.Def_WE_SumcheckFold

open AdvancedEncryption.WE.SumcheckFold

theorem solution
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {M : ℕ} (c : Fin M → F) (hc : ∃ k : Fin M, c k ≠ 0) :
    (Finset.univ.filter (fun r : F => foldedEval c r = 0)).card ≤ M - 1 := by
  let P : Polynomial F := ∑ k : Fin M, Polynomial.C (c k) * Polynomial.X ^ k.val
  have hP_eval : ∀ r : F, P.eval r = foldedEval c r := by
    intro r
    simp [P, foldedEval, Polynomial.eval_finsetSum]
  have hP_coeff : ∀ m : ℕ, P.coeff m = ∑ k : Fin M, c k * (if m = k.val then (1 : F) else 0) := by
    intro m
    simp [P, Polynomial.coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  obtain ⟨k₀, hk₀⟩ := hc
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc0 : P.coeff k₀.val = 0 := by rw [h0]; simp
    rw [hP_coeff] at hc0
    have hsum : (∑ k : Fin M, c k * (if k₀.val = k.val then (1 : F) else 0)) = c k₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        have hne : k₀.val ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hsum] at hc0
    exact hk₀ hc0
  have hdeg : P.natDegree ≤ M - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hP_coeff]
    apply Finset.sum_eq_zero
    intro k _
    have hne : m ≠ k.val := by have := k.isLt; have := k₀.isLt; omega
    simp [hne]
  have hsub : Finset.univ.filter (fun r : F => foldedEval c r = 0) ⊆ P.roots.toFinset := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
    exact hr
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hdeg))
