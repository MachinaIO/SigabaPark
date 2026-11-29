import Definitions.Def_WE_RefutationHybrid

open AdvancedEncryption.WE.RefutationHybrid

theorem solution {N : ℕ}
    (F : List (Clause N)) (c : Clause N) (t : ℕ)
    (hder : ResDerivable F c t) :
    (∀ σ : Fin N → Bool, evalCNF σ F → evalClause σ c) ∧
    (c = [] → ∀ σ : Fin N → Bool, ¬ evalCNF σ F) := by
  have hsound : ∀ σ : Fin N → Bool, evalCNF σ F → evalClause σ c := by
    intro σ hF
    induction hder with
    | axiom_step hc =>
      exact hF _ hc
    | res_step v _ _ ih1 ih2 =>
      rcases ih1 with ⟨l1, hl1, he1⟩
      rcases ih2 with ⟨l2, hl2, he2⟩
      by_cases hv : σ v = true
      · by_cases hl2_eq : l2 = (v, false)
        · subst hl2_eq
          simp [evalLit, hv] at he2
        · refine ⟨l2, ?_, he2⟩
          simp only [AdvancedEncryption.WE.RefutationHybrid.resolvent,
            List.mem_append, List.mem_filter, decide_eq_true_eq]
          exact Or.inr ⟨hl2, hl2_eq⟩
      · by_cases hl1_eq : l1 = (v, true)
        · subst hl1_eq
          simp [evalLit, hv] at he1
        · refine ⟨l1, ?_, he1⟩
          simp only [AdvancedEncryption.WE.RefutationHybrid.resolvent,
            List.mem_append, List.mem_filter, decide_eq_true_eq]
          exact Or.inl ⟨hl1, hl1_eq⟩
  refine ⟨hsound, ?_⟩
  intro hc σ hF
  rcases hsound σ hF with ⟨l, hl, _⟩
  rw [hc] at hl
  simp at hl
