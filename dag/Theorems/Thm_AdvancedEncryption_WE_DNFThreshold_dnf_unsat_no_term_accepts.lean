import Definitions.Def_WE_DNFThreshold

open AdvancedEncryption.WE.DNFThreshold

/-- If a DNF formula `φ` evaluates to `false` on `x`, then no term `t ∈ φ` accepts `x`. -/
theorem AdvancedEncryption.WE.DNFThreshold.dnf_unsat_no_term_accepts
    (n : ℕ) (φ : DNF n) (x : Fin n → Bool)
    (h : evalDNF φ x = false) :
    ∀ t ∈ φ, evalTerm t x = false := by
  sorry
