import Definitions.Def_WE_DNFThreshold

open AdvancedEncryption.WE.DNFThreshold

/-- Any accepting term `t ∈ φ` of a DNF formula `φ` computing `n`-bit parity must contain
every variable `i : Fin n` (hence accepts at most one input, forcing `φ` to have at least
`2^(n - 1)` terms). -/
theorem AdvancedEncryption.WE.DNFThreshold.parity_term_must_contain_all_vars
    (n : ℕ) (φ : DNF n) (t : Term n) (x : Fin n → Bool)
    (hφ : ∀ y : Fin n → Bool, evalDNF φ y = parity y)
    (ht : t ∈ φ) (hx : evalTerm t x = true) :
    isCompleteTerm t := by
  sorry
