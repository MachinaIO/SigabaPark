import Definitions.Def_WE_DNFThreshold

open AdvancedEncryption.WE.DNFThreshold

theorem solution
    (n : ℕ) (φ : DNF n) (x : Fin n → Bool)
    (h : evalDNF φ x = false) :
    ∀ t ∈ φ, evalTerm t x = false := by
  unfold evalDNF at h
  simpa [List.any_eq_false] using h
